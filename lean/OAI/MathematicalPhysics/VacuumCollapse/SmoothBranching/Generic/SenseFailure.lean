module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.SenseDeck
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.SenseAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Entrance
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.UPar
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.CubeOps

/-!
# Failure generates conflict

If sensing fails on a fat set, choose a fat word (coordinates in the Weyl
box). In a neighborhood we have a smooth bank of readings taking arbitrary
word coordinates and agreeing with public sensors on word witnesses.
Baire obstruction + plateau release + link sampler now yields a conflict.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic

set_option autoImplicit false

@[expose] public section

open Sense Bichar Stab Cal Filter Set Topology
open scoped ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise

noncomputable section

namespace Arena

variable (u : Arena)

/-- Box decoding in an arena, containing only bright monomials. -/
def decode (d : ℕ) : Box d →ₗ[ℝ] Word :=
  (Weyl.WOp.cut (lit u.s.toTake)).comp (Box.make d)

/-- Public sample in the arena. -/
def publicSample (p : Page) : Hb.Sample :=
  let v := u.star p
  u.panel.kit.sample u.panel.j v.site.i v.cmd.knobs 0

/-- Vanishing of the public sensors on a box coordinate. -/
def silent [Tracks] (L : Finset Code.Link) (d : ℕ) (p : Page) (a : Box d) : Prop :=
  let v := u.star p
  let W := u.decode d a
  u.Has p ∧ ∀ i : L, Tendsto (fun ab => (sensor (u.publicSample p) u.panel.j.d i).read
    v.site.i (v.mode W) ab.1 ab.2) (atBot ×ˢ atTop) (𝓝 0)

end Arena

namespace Arena.Good
open scoped Ultra.UPar

variable [Stadium] [SiteCore] [SiteData] [Entrance] {u : Arena} {p : Page}
  (h : u.Good) (hp : u.Has p)
include h hp

lemma rates_star : (u.star p).rates = u.s.rates := (h.cast hp).rates

lemma fast : ∀ n ∈ u.panel.j.c.nodes, 4 ≤ u.panel.j.d.rate n - u.panel.j.d.gap := by
  rw [show u.panel.j = u.env.job _ from (h.cast hp).job.symm.trans (h.keyed hp).job]
  change ∀ n ∈ u.env.circuit.nodes, 4 ≤ u.env.design.rate n - u.env.design.gap
  have l := (h.story hp).legit
  have : 5 ≤ u.env.θ.Λ := by upar at l.farm.turf.tower
  intro n hn
  linarith [l.design.gap.2,(l.design.rate n hn).1]

open Weyl in
lemma decode_read {W : Word} {d} (a : W.depth ≤ d) (b : 1000*d < u.θ.B)
    (c : W.On (fun m => m.gain (u.star p).rates.weight ≤ u.θ.α^9))
    (pr : ProperWord W) :
    u.decode d (Box.read d W) = W := by
  rw [decode, LinearMap.comp_apply, Box.make_read a]
  apply WOp.On.cut_eq
  rw [h.rates_star hp] at c
  intro m hm
  refine ⟨?_,?_,c m hm⟩
  · have : m.depth ≤ d := WOp.depth_le.mp a m hm
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ this) b
  · rcases pr.1 m hm with rfl | j
    · exact le_refl _
    · omega

lemma arrangements (d) (a : Box d) :
    ∃ c, Arrangement (u.star p).toTake (u.decode d a) c := by
  apply exists_arrangement _ (h.story hp).aligned.valid
  unfold lit
  rw [h.rates_star hp]
  exact Weyl.WOp.on_cut _ _

open Hb

variable [ScreenAPI] [MarkAPI]

lemma report (d : Panel.Dial u.panel) (m : Tensor 0 u.panel.M) :
    d.Report (u.star p).site.program (u.G (p,0),m) (u.publicSample p)
      (u.star p).site.i (unmask m) where
  z := (h.starKnobs hp).symm
  mode _ _ := .rfl
  label b := by
    unfold Panel.Dial.event
    change _ =ᶠ[𝓝 (linkEvent (u.panel.z (u.G (p,0))) _)] _
    rw [h.starKnobs hp]
    exact (h.matchesKit hp).sample.U _ (by simp [d.he])
  metric t ht := by
    dsimp only
    have s := h.screen hp
    have hx := MarkAPI.protected_in s.works s.mounted
    let x := (u.star p).site.program.point (u.panel.metric (u.G (p,0))) d.w.cord t
    obtain ⟨n,y,hy,e⟩ := @hx x (.inr (mem_iUnion₂.mpr ⟨_,d.hw,t,ht,rfl⟩))
    have S : keyhole ∈ 𝓝 x := by
      rw [← e]
      let w := tx (n * u.panel.j.P) (0 : SmoothBranching.V 3)
      have a : Tendsto (fun z => z - w) (𝓝 (y+w)) (𝓝 y) := by
        simpa using (continuousAt_id (x := y+w)).tendsto.sub_const w
      filter_upwards [a.eventually (mem_interior_iff_mem_nhds.mp hy)] with z hz
      simpa [keyhole,w,sp_sub] using hz
    filter_upwards [S] with z hz
    rw [h.starMetric hp]
    exact (h.eqOn hp hz).symm

variable [Tracks] [CellAPI] [TailAPI] [ReadingAPI]

lemma silent_level {L} {d} {a} (f : u.silent L d p a) {bank : u.panel.Deck L}
    {m} (lit : bank.Lit (u.G (p,0),m))
    (mm : unmask m = (u.star p).mode (u.decode d a)) :
    bank.level (u.G (p,0),m) = 0 := by
  apply Panel.Base.level_zero (h.screen hp).toBase lit (fun i s => h.report hp (bank.dial i s) m)
  rw [mm]
  exact f.2

end Arena.Good

/-! ## Adding word coordinates as nuisance variables

The mode depends linearly on word coordinates; each partial evaluation has a
capturable fine field (via arrangement). Therefore we can run the criterion
over the full coordinate space, using a product of those fields as background.
Keep a separate term for the word at the center, to hit the exact (totalized)
field when the coordinates return there.
-/

open Ultra in
lemma fine_family {B} {p : Params B} {E : Type} [NormedAddCommGroup E] {ι : Type}
    [Fintype ι] (f : ι → Params B → E) (h : ∀ i, Fine p (f i)) :
    Fine p (fun x i => f i x) :=
  fun b x c => Bound.trans (.of_le (.of_forall (b.N_nonneg _)) (.of_forall (b.N_pi_le_sum _)))
    (.sum (f := fun i => b.N (f i x)) fun i _ => h i b x c)

namespace Patch

open Module

abbrev Space (A : Type) [NormedAddCommGroup A] [NormedSpace ℝ A] (E : Type) :=
  E × (Fin (finrank ℝ A) → E)

variable {B : Finset Meter} {p : Params B}
  {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type} [AddCommGroup F] [Module ℝ F]

def j (a : A) (z : Space A E × A) : E :=
  z.1.1 + ∑ i, (finBasis ℝ A).coord i (z.2 - a) • z.1.2 i

lemma collapse (a : A) (z : Space A E) : j a (z,a) = z.1 := by simp [j]

lemma smooth (a : A) : ContDiff ℝ 3 (j (E := E) a) := by
  refine (contDiff_fst.comp contDiff_fst).add (ContDiff.sum fun i _ => ?_)
  refine ContDiff.smul ?_ ((contDiff_apply ℝ E i).comp (contDiff_snd.comp contDiff_fst))
  exact ((finBasis ℝ A).coord i).toContinuousLinearMap.contDiff.comp (contDiff_snd.sub contDiff_const)

lemma exists_pack (a : A) (P : E →ₗ[ℝ] F) (S : Set (Params B)) (L : Params B → A →ₗ[ℝ] F)
    (f : A → Params B → E) (hf : ∀ z, Fine p (f z))
    (e : ∀ x ∈ S, ∀ z, P (f z x) = L x z) :
    ∃ g : Params B → Space A E, Fine p g ∧ (∀ x, j a (g x,a) = f a x) ∧
      (∀ x ∈ S, ∀ z, P (j a (g x,z)) = L x z) := by
  refine ⟨_, (hf a).pair (fine_family (fun i => f (finBasis ℝ A i)) fun _ => hf _),
    fun x => collapse a _, ?_⟩
  intro x hx z
  simp only [j, map_add, map_sum, map_smul, e x hx]
  have v := congrArg (L x) ((finBasis ℝ A).sum_repr (z-a))
  simp only [map_sum,map_sub (L x),map_smul] at v
  exact (congrArg _ v).trans (add_sub_cancel ..)

lemma secondCountable (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] : SecondCountableTopology X := inferInstance

end Patch

namespace Arena.Good

variable [Tracks] [Stadium] [SiteCore] [SiteData] [Entrance]
  {u : Arena} {p : Page} (h : u.Good) (hp : u.Has p)
include h hp

lemma pack [Audio] {d} (a : Box d) :
    ∃ (c : Choir) (g : Params u.B → Patch.Space (Box d) (Tensor 0 u.panel.M)),
      Arrangement (u.star p).toTake (u.decode d a) c ∧ Fine (p,0) g ∧
      (∀ x, Patch.j a (g x,a) = u.choir c x) ∧
      (∀ p', u.Has p' → ∀ z,
        unmask (Patch.j a (g (p',0),z)) = (u.star p').mode (u.decode d z)) := by
  choose c hc using h.arrangements hp d
  have aud z := Audio.audible h hp (hc z).ok
  obtain ⟨g,fg,cg,eg⟩ := Patch.exists_pack a unmaskₗ u.U
    (fun x => (u.a.play x).mode.comp (u.decode d)) (fun z => u.choir (c z))
    (fun z => (aud z).fine) (fun x hx z => (unmaskₗ_apply _).trans <|
    ((aud z).capture hx).trans <|
      (hc z).mode _ ((h.basic.cast x hx).period.trans (h.cast hp).period.symm)
        ((h.basic.cast x hx).rates.trans (h.rates_star hp).symm))
  exact ⟨c a,g,hc a,fg,cg,fun q hq z => (unmaskₗ_apply _).symm.trans (eg (q,0) hq z)⟩

open Hb
variable [ScreenAPI] [MarkAPI] [CellAPI] [TailAPI] [ReadingAPI]

lemma rule_bank {L d} {a : Box d} {c} {bank : u.panel.Deck L}
    (dim : 4 * (Weyl.Mono.box d).card < L.card)
    (lit : bank.Lit (desk u p c)) (fat : FatAt (u.silent L d) p a)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {g : Params u.B → E} (fg : Fine (p,0) g)
    {j : E × Box d → Tensor 0 u.panel.M} (dj : ContDiff ℝ 3 j)
    (r : ∀ x, j (g x,a) = u.choir c x)
    (m : ∀ p', u.Has p' → ∀ z, unmask (j (g (p',0),z)) = (u.star p').mode (u.decode d z)) :
    ∃ w : u.panel.Mix L, w.sum ≠ 0 ∧
      Rule (p,0) (u.panel.Extra u.G (u.choir c) p) (w.small bank) := by
  have s := h.screen hp
  obtain ⟨I,l,n,x,y,hx,hr,hy,t⟩ := fat
  have hd : Module.finrank ℝ (Box d) < Module.finrank ℝ (L → ℝ) := by
    rw [Box.finrank]
    simpa using dim
  have df : ContDiffAt ℝ 3 (fun z : u.panel.Desk × Box d => bank.level z.1)
      ((u.G (p,0),j (g (p,0),a)),a) := by
    rw [r]
    exact ((h.desk_base hp c).level_cd lit).comp (f := Prod.fst) (desk u p c,a) contDiffAt_fst
  have tend : Tendsto (fun i => (u.G (x i,0),j (g (x i,0),y i))) l (𝓝 (desk u p c)) := by
    rw [desk, ← r]
    have hq : Tendsto (fun i => (x i,0)) l (𝓝 ((p,0) : Params u.B)) :=
      hx.prodMk_nhds tendsto_const_nhds
    exact (s.fine.continuousAt.tendsto.comp hq).prodMk_nhds (dj.continuous.continuousAt.tendsto.comp
      ((fg.continuousAt.tendsto.comp hq).prodMk_nhds hy))
  have hz : ∀ᶠ i in l, bank.level (u.G (x i,0),j (g (x i,0),y i)) = 0 := by
    filter_upwards [t,tend.eventually lit.eventually] with i wi li
    exact h.silent_level wi.1 wi li (m _ wi.1 _)
  obtain ⟨f,ne,v,ru⟩ := s.rule_extra fg dj.contDiffAt df hd hx hy hr hz
  rw [← funext r]
  exact ⟨⟨f,v⟩,ne,ru⟩

variable [BridgeAPI] [TransferAPI] [ShrinkAPI] [Audio] [Kick.SamplerAPI]

lemma silent_conflict {L d} {a : Box d} (sub : L ⊆ u.panel.j.c.links)
    (dim : 4 * (Weyl.Mono.box d).card < L.card)
    (pr : ProperWord (u.decode d a)) (fat : FatAt (u.silent L d) p a) :
    Conflict u p (u.decode d a) := by
  obtain ⟨c,g,hc,fg,r,m⟩ := h.pack hp a
  obtain ⟨bank,lit⟩ := (h.desk_base hp c).deck sub (h.fast hp)
  obtain ⟨w,ne,ru⟩ := h.rule_bank hp dim lit fat fg (Patch.smooth a) r m
  exact h.conflict hp lit hc pr ne ru

open scoped Weyl

omit hp in
lemma detects_of_resolved :
    ∀ᶠ p in residual Page, u.Has p → (∀ W, Conflict u p W → W = 0) → (u.star p).Detects := by
  have f : ∀ᶠ p in residual Page, ∀ L ∈ u.panel.j.c.links.powerset,
      ∀ d a, u.silent L d p a → FatAt (u.silent L d) p a :=
    (eventually_countable_ball (Finset.countable_toSet _)).mpr fun _ _ =>
      eventually_countable_forall.mpr fun d =>
        letI : SecondCountableTopology (Box d) := Patch.secondCountable _
        residual_fat _
  filter_upwards [f] with p fp hp resolve
  unfold Console.Detects
  rw [(h.cast hp).kit,(h.cast hp).job]
  intro L d sub small dim W hw bright pr reads
  let a := Box.read d W
  have e : u.decode d a = W := h.decode_read hp hw small bright pr
  have s : L ⊆ u.panel.j.c.links := fun {i} => sub i
  have t : u.silent L d p a := by
    refine ⟨hp,?_⟩
    rw [e]
    exact reads
  rw [← e]
  exact resolve _ (h.silent_conflict hp s dim (e.symm ▸ pr)
    (fp L (Finset.mem_powerset.mpr s) _ _ t))

end Arena.Good

end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic
