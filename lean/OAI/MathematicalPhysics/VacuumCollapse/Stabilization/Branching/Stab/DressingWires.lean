module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.StationEquipment
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Palette
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabSeamUpper
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.DressingFill
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.RankOcclusion
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab

open scoped Names

open_stabilization_methods

/-!
# Preparing the pure-tape solve

From joint rank and seam controllability, obtain wires and probes
passing the square test for tuning (Hc7). On the stable branch, this
doesn't need any probes, and we also show persistence of the test
for fixed wires. Uses only I plays and detuning, after obtaining
the joint test inputs.
-/

set_option autoImplicit false

noncomputable section

section
open scoped SmoothBranching.Ultra.UPar
open SmoothBranching SmoothBranching.Stab

open Cal Set Filter SmoothBranching.Ultra
open Function (Surjective Injective)
open Module (finrank)
open Stab.Pure
open scoped Topology SmoothBranching.FastInstances

/-! ## Pins -/

section
variable {ι E : Type} [AddCommGroup E] [Module ℝ E]

/-- Choose just as many probes as dimensions. -/
lemma select [FiniteDimensional ℝ E] (p : ι → E →ₗ[ℝ] ℝ)
    (hp : ∀ x, (∀ i, p i x = 0) → x = 0) {n : ℕ} (hn : finrank ℝ E = n) :
    ∃ s : Fin n → ι, ∀ x, (∀ j, p (s j) x = 0) → x = 0 := by
  induction n generalizing E with
  | zero =>
    have := Module.finrank_zero_iff.mp hn
    exact ⟨Fin.elim0, fun _ _ => Subsingleton.elim ..⟩
  | succ n ih =>
    have : Nontrivial E := (Module.finrank_pos_iff (R := ℝ)).mp (by omega)
    obtain ⟨x, hx⟩ := exists_ne (0 : E)
    obtain ⟨i, hi⟩ := not_forall.mp (mt (hp x) hx)
    have top := LinearMap.range_eq_top.mpr (show Surjective (p i) from
      fun b => ⟨(b / p i x) • x, by rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hi]⟩)
    have h := (p i).finrank_range_add_finrank_ker
    rw [top, finrank_top, Module.finrank_self] at h
    obtain ⟨s, hs⟩ := ih (fun j => (p j).domRestrict (p i).ker)
      (fun y hy => Subtype.ext (hp y hy)) (by omega)
    refine ⟨Fin.cons i s, fun y hy => ?_⟩
    exact congrArg Subtype.val (hs ⟨y, by simpa using hy 0⟩ (fun j => by simpa using hy j.succ))

lemma complement [FiniteDimensional ℝ E] {F : Type} [AddCommGroup F] [Module ℝ F]
    (t : E →ₗ[ℝ] F) (hs : Surjective t) {m : ℕ} (he : finrank ℝ F + m = finrank ℝ E)
    (p : ι → E →ₗ[ℝ] ℝ) (hp : ∀ x, (∀ i, p i x = 0) → x = 0) :
    ∃ s : Fin m → ι, ∀ x, t x = 0 → (∀ j, p (s j) x = 0) → x = 0 := by
  have dim := t.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hs, finrank_top] at dim
  obtain ⟨s, h⟩ := select (fun i => (p i).domRestrict t.ker)
    (fun x hx => Subtype.ext (hp x hx)) (show finrank ℝ t.ker = m by omega)
  exact ⟨s, fun x htx hx => congrArg Subtype.val (h ⟨x, htx⟩ hx)⟩

end

variable {θ : Turf} {n m : ℕ}

variable [Tracks] {τ : Take θ}

abbrev Space (τ : Take θ) (cs : Fin n → Page) :=
  τ.loopKernel (wind cs)

def probe (p : Probe θ n) : V n × Song θ →ₗ[ℝ] ℝ :=
  p.read.comp (LinearMap.id.prodMap Song.body)

lemma separates {cs : Fin n → Page} {a : V n} {g : Song θ}
    (hl : τ.Loop (wind cs a) g) (h : ∀ p, probe p (a, g) = 0) : (a, g) = 0 := by
  obtain rfl : a = 0 := funext fun i => h (.coeff i)
  rw [map_zero] at hl
  refine Prod.ext rfl (Song.ext (hl.1.trans ?_) (Body.ext ?_ ?_))
  · simp
  · funext t x
    exact (Module.forall_dual_apply_eq_zero_iff ℝ _).mp (fun f => h (.field t x f))
  · funext t
    exact (Module.forall_dual_apply_eq_zero_iff ℝ _).mp (fun f => h (.slot t f))

/-! ## Detuning map on seam loops -/

variable {r : Gear.Rack} {cs : Fin n → Page}

/-- Conditions for detuning linear algebra on the loop space with given wires. -/
structure Setup (τ : Take θ) (r : Gear.Rack) (cs : Fin n → Page) : Prop where
  ready : τ.Ready
  lic : MR.Licensed r τ.u
  built : ∀ i, Page.Built θ (cs i)

omit [Tracks] in
lemma spool_built (hb : ∀ i, Page.Built θ (cs i)) (a) : Page.Built θ (wind cs a) := by
  rw [wind_apply]
  exact (Page.builtSubmodule θ).sum_mem fun _ _ => (hb _).smul _

variable [StateAPI] [MR.IsoAPI]

lemma clean_loop (h : Setup τ r cs) (x : Space τ cs) : MR.Clean 100 r.keep x.val.2.u :=
  let hl := Take.mem_loopKernel.mp x.property
  let ⟨_, hm⟩ := hl.volume h.ready (spool_built h.built _).wrap
  (MR.IsoAPI.clean (by upar at h.ready.valid.tower) ⟨_, hm.1⟩).mono (subset_univ _)

def tune (h : Setup τ r cs) : Space τ cs →ₗ[ℝ] (r.nodes → ℝ) where
  toFun x := τ.dtune r x.val.2.u
  map_add' x y := by
    have := h.lic.linear (clean_loop h x) (clean_loop h y) 1 1
    simp only [one_smul] at this
    exact this
  map_smul' a x := by
    have := h.lic.linear (clean_loop h x) (clean_loop h x) a 0
    simp only [zero_smul, add_zero] at this
    exact this

variable [PinAPI]

omit [StateAPI] [MR.IsoAPI] in
lemma count (h : Setup τ r cs) :
    Count (V n) (Space τ cs) (τ.Clears 1 (wind cs)) :=
  PinAPI.loop h.ready _ (fun _ => (spool_built h.built _).wrap)

/-- Given reachability and clearing, add just enough probes. -/
lemma square (h : Setup τ r cs) (hc : τ.Clears 1 (wind cs))
    (hs : Surjective (tune h)) (hn : r.nodes.card + m = n) :
    ∃ p : Fin m → Probe θ n, Square τ r cs p := by
  have := (count h).fd
  have he : finrank ℝ (r.nodes → ℝ) + m = finrank ℝ (Space τ cs) := by
    rw [(count h).clears_iff.mp hc, Module.finrank_pi, Module.finrank_pi,
      Fintype.card_fin, Fintype.card_coe, hn]
  obtain ⟨p, hp⟩ := complement (tune h) hs he
    (fun q => (probe q).domRestrict (Space τ cs))
    (fun x hx => Subtype.ext (separates (Take.mem_loopKernel.mp x.property) hx))
  refine ⟨p, hn, fun a g hl ht hpins => ?_⟩
  have zero := hp ⟨(a, g), Take.mem_loopKernel.mpr hl⟩ ht (fun i => congrFun hpins i)
  exact Prod.mk.inj (congrArg Subtype.val zero)

/-- Partial converse without probes. -/
lemma onto (h : Setup τ r cs) (q : Square τ r cs Fin.elim0) :
    Surjective (tune h) := by
  have := (count h).fd
  have hi : Injective (tune h) := (injective_iff_map_eq_zero _).mpr fun x hx =>
    let hz := q.inj _ _ (Take.mem_loopKernel.mp x.property) hx (Subsingleton.elim ..)
    Subtype.ext (Prod.ext hz.1 hz.2)
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank _).mp hi
  refine (LinearMap.finrank_le_finrank_of_injective hi).antisymm (le_trans ?_ (count h).lower)
  rw [Module.finrank_pi, Module.finrank_pi, Fintype.card_fin, Fintype.card_coe]
  have := q.count
  omega

/-! ## Assembling two sets of wires -/

omit [Tracks] [StateAPI] [MR.IsoAPI] [PinAPI] in
lemma combine {ι : Type} [Fintype ι] (ps : ι → Page) (hp : ∀ i, Page.Built θ (ps i))
    (d : V m →ₗ[ℝ] Page) (hd : ∀ b, Page.Built θ (d b)) :
    ∃ cs : Fin (Fintype.card ι + m) → Page, (∀ i, Page.Built θ (cs i)) ∧
      (∀ i, ∃ a, wind cs a = ps i) ∧ (Cx.map d).range ≤ (Cx.map (wind cs)).range := by
  let b := Pi.basisFun ℝ ι
  let e : V (Fintype.card ι + m) ≃ₗ[ℝ] (ι → ℝ) × V m :=
    LinearEquiv.ofFinrankEq _ _ (by
      simp only [Module.finrank_prod, V, Module.finrank_pi, Fintype.card_fin])
  let f := b.constr ℝ (fun i => (⟨ps i, hp i⟩ : Page.builtSubmodule θ))
  let l := (((Page.builtSubmodule θ).subtype.comp f).coprod d).comp e.toLinearMap
  obtain ⟨cs, hl⟩ : ∃ cs, wind cs = l ∧ (∀ i, cs i ∈ l.range) := by
    let g := Pi.basisFun ℝ (Fin (Fintype.card ι + m))
    refine ⟨fun i => l (g i), ?_, fun i => ⟨_, rfl⟩⟩
    apply g.ext
    intro i
    simp [wind_apply, g]
  refine ⟨cs, fun i => ?_, ?_⟩
  · obtain ⟨x, hx⟩ := hl.2 i
    rw [← hx]
    exact (f _).property.add (hd _)
  rw [hl.1]
  have leq (x : (ι → ℝ) × V m) : l (e.symm x) = (f x.1).val + d x.2 := by simp [l]
  refine ⟨fun i => ⟨e.symm (b i, 0), ?_⟩, ?_⟩
  · simp only [leq, f, Module.Basis.constr_basis, map_zero, add_zero]
  · rintro _ ⟨y, rfl⟩
    refine ⟨Cx.map (e.symm.toLinearMap.comp (LinearMap.inr ..)) y, ?_⟩
    ext w
    simp [leq]

lemma square_with (v : τ.Ready) (lic : MR.Licensed r τ.u)
    (joint : ∀ a, ∃ p g, Page.Built θ p ∧ τ.Loop p g ∧ τ.dtune r g.u = a)
    (d : V m →ₗ[ℝ] Page) (hd : ∀ b, Page.Built θ (d b)) (hc : τ.Clears 1 d) :
    ∃ (n : ℕ) (cs : Fin n → Page), (∀ i, Page.Built θ (cs i)) ∧
      ∃ p : Fin m → Probe θ n, Square τ r cs p := by
  let b := Pi.basisFun ℝ (↥r.nodes)
  choose ps g hp hl ht using fun i => joint (b i)
  obtain ⟨cs, hb, hs, he⟩ := combine ps hp d hd
  refine ⟨_, cs, hb, square ⟨v, lic, hb⟩ (hc.mono (fun _ h => he h)) ?_ (by rw [Fintype.card_coe])⟩
  rw [← LinearMap.range_eq_top, eq_top_iff, ← b.span_eq, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  obtain ⟨a, ha⟩ := hs i
  have hh := ha.symm ▸ hl i
  exact ⟨⟨(a, g i), Take.mem_loopKernel.mpr hh⟩, ht i⟩

variable [CircleAPI] [Green.Cold] [Green.Dichotomy]

section

variable [SiteCore] [SiteData] [Cusp.Engine] [PaletteAPI] [KeyAPI]

/-- Wires for a latched station. -/
public lemma Latch.exists_square {e : Env} {laser : Bool} {s : Console e.θ}
    (h : Latch e laser s) :
    ∃ (m : ℕ), (s.Stable → m = 0) ∧
      ∃ (n : ℕ) (cs : Fin n → Page), (∀ i, Page.Built e.θ (cs i)) ∧
        ∃ p : Fin m → Probe e.θ n, Square s.toTake s.cmd.rack cs p := by
  have hj (a) : ∃ p g, Page.Built e.θ p ∧ s.Loop p g ∧ s.dtune s.cmd.rack g.u = a :=
    let ⟨_, _, _, hit, he, _⟩ := h.playable.joint a 0
    ⟨_, _, hit.tape, hit.loop, he⟩
  by_cases st : s.Stable
  · refine ⟨0, fun _ => rfl, square_with h.ready h.palette.arms.licensed hj 0
      (fun _ => Page.built_zero _) (st.clears h.ready ?_ _)⟩
    simpa using h.ready.unit
  · obtain ⟨m, R, d, hd⟩ := h.playable.circle.chart h.ready
    exact ⟨m, (fun h => (st h).elim), square_with h.ready h.palette.arms.licensed hj _
      hd.built (hd.clears 1 norm_one)⟩

end

/-! ## Persistence of square test -/

variable {σ : Hy (Take θ)}

/-- A reachable detuning at a stable station continues to nearby reachable
detunings using the very same wires. -/
lemma continue_tune (h : Setup τ r cs) (l : τ.Limit σ) (st : τ.Stable)
    (hu : MR.Approach 100 r.keep uf (fun _ => σ.u) τ.u)
    {d} (hd : d ∈ (tune h).range) :
    ∃ f : Hy (r.nodes → ℝ), Near (𝓝 d) f ∧
      Ev (∀ h' : Setup σ r cs, f ∈ (tune h').range) := by
  obtain ⟨x, rfl⟩ := hd
  obtain ⟨g, hl, -, hv⟩ := l.stable_loop st (Take.mem_loopKernel.mp x.property)
    (spool_built h.built _).wrap
  refine ⟨σ.dtune r g.u, ?_, hl.mono fun hh _ =>
    ⟨⟨(_, _), Take.mem_loopKernel.mpr hh⟩, rfl⟩⟩
  refine h.lic.tendsto_diff hu (MR.IsoAPI.small_approach (k := θ.S * 97 / 100)
    (by upar at l.ready.valid.tower) (clean_loop h x) ?_)
  obtain ⟨b, hm, he⟩ := hv
  exact ⟨b, hm.mono fun hh => hh.1, he⟩

/-- Continue a stable square test with zero pins. -/
public theorem Pure.Square.persists (q : Square τ r cs Fin.elim0) (l : τ.Limit σ) (st : τ.Stable)
    (lic : MR.Licensed r τ.u) (hu : MR.Approach 100 r.keep uf (fun _ => σ.u) τ.u)
    (hb : ∀ i, Page.Built θ (cs i)) :
    Ev (Square σ r cs Fin.elim0) := by
  let b := Pi.basisFun ℝ (↥r.nodes)
  have h : Setup τ r cs := ⟨l.ready, lic, hb⟩
  choose f ht hf using fun i =>
    continue_tune h l st hu (d := b i) (onto h q _)
  have span : Ev (LinearIndependent ℝ (fun i => f i)) :=
    (tendsto_pi_nhds.mpr ht).eventually
      (isOpen_setOfPred_linearIndependent.mem_nhds b.linearIndependent)
  have cols : Ev (∀ i (h' : Setup σ r cs), f i ∈ (tune h').range) :=
    eventually_all.mpr hf
  filter_upwards [l.priced.venue, l.stable st, lic.persists hu, span, cols] with _ v st' lic' hi hw
  have h' : Setup σ r cs := ⟨v, lic', hb⟩
  have hs : Surjective (tune h') := by
    rw [← LinearMap.range_eq_top, eq_top_iff,
      ← hi.span_eq_top_of_card_eq_finrank' (Module.finrank_pi ℝ).symm, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact hw i h'
  obtain ⟨p, hp⟩ := square h' (st'.clears v (by simpa using v.unit) _) hs q.count
  exact Subsingleton.elim p Fin.elim0 ▸ hp

end

/-! ## Preparing desks -/

section
open SmoothBranching SmoothBranching.Stab

open Cal

open Stab.Pure

variable [SiteCore] [SiteData] [Cusp.Engine] [Tracks] {e : Env} {laser : Bool} {s : Console e.θ}

variable [ActAPI]

lemma multi (h : Latch e laser s) {r : Meter → Entry} {g : Meter → Song e.θ}
    {v : Meter → Ground (EAlg.Ten ℝ)}
    (hit : ∀ i : Meter, s.Hit s.cmd (r i) (g i) (v i))
    (ht : ∀ i, s.dtune s.cmd.rack (g i).u = 0)
    (ho : ∀ i, ∀ j ∈ s.board,
      s.doutputs (g i).u (v i) (r i).2.1 (r i).2.2 j = if j = i then 1 else 0)
    (z : Volts s.board) :
    let x := Recipe.columns (fun i => r i.1) z
    let a := Recipe.columns (fun i => g i.1) z
    let b := Recipe.columns (fun i => v i.1) z
    s.Hit s.cmd x a b ∧ s.dtune s.cmd.rack a.u = 0 ∧
    ∀ i : s.board, s.doutputs a.u b x.2.1 x.2.2 i = z i := by
  let m := h.poised
  have hz := fun (i : s.board) (_ : i ∈ Finset.univ) => (hit i).smul m (z i)
  simp only [Recipe.columns_apply, Console.doutputs]
  refine ⟨Run.Hit.sum m hz, ?_, fun i => ?_⟩
  · rw [Run.Hit.dtune_sum m hz, Finset.sum_eq_zero]
    intro i _
    rw [(hit _).dtune_smul m, ht, smul_zero]
  · rw [Run.Hit.doutputs_sum m hz i.2]
    have hq (j : s.board) :
        s.toRun.doutputs s.cmd (g j).u (v j) (r j).2.1 (r j).2.2 i = if i = j then 1 else 0 := by
      simpa only [Console.doutputs, Subtype.val_inj] using ho j i i.2
    simp_rw [(hit _).doutputs_smul m _ i.2, hq]
    simp

lemma mix (h : Latch e laser s) (hs : Page.Built e.θ s.tape)
    {n m : ℕ} {cs : Fin n → Page} (hb : ∀ i, Page.Built e.θ (cs i))
    (p : Fin m → Probe e.θ n) :
    ∃ c : Recipe, c.Built s n ∧ c.seed = s.input ∧ c.spool n = cs ∧
      c.Legal s n ∧ c.Matched s p := by
  choose r g v hit ht ho using fun i => h.playable.joint 0 (fun j => if j = i then 1 else 0)
  let pin := ((pins p).comp (LinearMap.inr ..)).comp Song.body
  let c : Recipe :=
    ⟨s.input, Function.extend Fin.val cs 0, r, fun i => Function.extend Fin.val (pin (g i)) 0⟩
  have hw : c.spool n = cs := funext fun _ => Fin.val_injective.extend_apply ..
  have built : c.Built s n :=
    ⟨hs, show ∀ i, Page.Built _ (c.spool n i) by rw [hw]; exact hb, fun _ => (hit _).tape⟩
  refine ⟨c, built, rfl, hw, built.legal ?_, ?_⟩
  · refine ⟨⟨h.deck.duet.union.studio.valid, h.keyed.inactive⟩,
      fun i => ⟨(hit i).valid, fun _ hk => (hit i).knobs _ (mt (fun ha => s.cmd.adjust_active ha) hk)⟩,
      fun i _ hk => (hit i).knobs _ ?_⟩
    exact Finset.disjoint_left.mp h.keyed.disjoint_presets_adjust hk
  · intro z
    have hh := multi h hit ht ho z
    refine ⟨_, _, hh.1, hh.2.1, ?_, hh.2.2⟩
    change pin _ = _
    funext i
    simp [Recipe.jolt, Recipe.boost, Recipe.columns_apply, c, Fin.val_injective.extend_apply]

public theorem makeDeskFill [StateAPI] [MR.IsoAPI] [PinAPI] [CircleAPI] [Green.Cold]
    [Green.Dichotomy] [PaletteAPI] [KeyAPI] [Gear.Climate] [PaletteGearAPI]
    [GraftAPI] [DeskService] [DeskMaker] : DeskFill where
  desk {e laser s} h hs := by
    obtain ⟨m, hm, n, cs, hb, p, hp⟩ := h.exists_square
    obtain ⟨c, built, seed, rfl, legal, matchp⟩ := mix h hs hb p
    have eq : Equipped s n m c s.graft := {
      tuned := h.tuned
      cold := ⟨h.deck.cues.k, h.keyed.slip, h.keyed.tilt⟩
      union := h.deck.duet.union
      guard := h.deck.duet.shielded.east.guard
      wired := ⟨_, h.palette.wired⟩
      readings := h.palette.outputs
      site := (GraftAPI.graft_self h.keyed).symm
      seed := seed
      legal := legal
      control := ⟨p, hp, matchp⟩ }
    obtain ⟨_, hw⟩ := DeskMaker.make eq
    exact ⟨_, rfl, hw, built, rfl, hm⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Stab.makeDeskFill

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab
