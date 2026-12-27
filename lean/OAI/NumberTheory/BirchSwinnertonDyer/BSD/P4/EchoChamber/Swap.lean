module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.EchoChamber.Endpoint
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Support
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Chart
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Safe
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Board


namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory

noncomputable section

namespace BSD.P4.EchoChamber

open P2

variable (R : Realization)

section Tower
open Probe

variable (p : Nat.Primes) (g : R.Γ)

/-- Relabel at a single level. -/
private def modHom (m : ℕ) : End (R.Wmod m) →+* End (R.Wmod m) where
  toFun := (R.modAction m).endPerm g
  map_mul' a b := by
    let e := (R.modAction m).act g
    exact e.conj_comp e e b.asHom a.asHom
  map_one' := ((R.modAction m).act g).conj_id
  map_add' a b := by
    let e := (R.modAction m).act g
    exact map_add (e.conj e) a.asHom b.asHom
  map_zero' := by
    let e := (R.modAction m).act g
    exact map_zero (e.conj e)

/-- Relabel on integral tower. -/
private def moveI : R.Fi p →+* R.Fi p :=
  (R.tower p).liftHom (fun k ↦ (modHom R g _).comp (R.redF p k)) <| by
    intro a m n h
    change R.red _ ((R.modAction _).endPerm g (R.redF p n a)) = _
    rw [R.red_modAction, R.red_redF']
    rfl

private lemma red_moveI (x : R.Fi p) (k : ℕ) :
    R.redF p k (moveI R p g x) = (R.modAction _).endPerm g (R.redF p k x) :=
  (R.tower p).red_liftHom ..

/-- Extend to rational tower. -/
private def move : R.F p →+* R.F p :=
  (R.fi_isSpan p).lift ((R.fi p).subtype.comp (moveI R p g))

private lemma move_coe (x : R.Fi p) :
    move R p g x = moveI R p g x :=
  (R.fi_isSpan p).lift_apply ..

private lemma move_mem {s : Set ℝ} {x : R.F p} (h : x ∈ R.Fsupport p s) :
    move R p g x ∈ R.Fsupport p (R.axis g '' s) := by
  obtain ⟨k,y,hy,he⟩ := h
  refine ⟨k, moveI R p g y, ?_, ?_⟩
  · intro m
    change R.redF p m (moveI R p g y) ∈ _
    rw [red_moveI]
    exact R.finiteSupport_move _ g (hy m)
  · rw [← map_nsmul, he, move_coe]

private lemma move_fixed {s : Set ℝ} (hg : ∀ z ∈ s, R.axis g z = z)
    {x : R.F p} (h : x ∈ R.Fsupport p s) : move R p g x = x := by
  obtain ⟨k,y,hy,he⟩ := h
  have hf : moveI R p g y = y := R.redF_ext p fun m ↦ by
    rw [red_moveI]
    exact R.finiteSupport_fixed _ (hy m) g hg
  apply RatSpan.nsmul_inj (p.val ^ k) (pow_pos p.prop.pos k)
  beta_reduce
  rw [← map_nsmul, he, move_coe, hf]

end Tower

variable [R.World]

/-- Swap the reserve axis to a fresh one at finite places,
preserving the ordinary external idempotent and gaining
commutation with background maps and the other factor.
All placed in one structure (incl. archimedean commutation,
which doesn't involve the swap). -/
private structure Swap (S : Set (R.W ⟶ R.W)) (t u : Set ℝ) where
  /-- Coefficient transform for external factor. -/
  adjust (p : Nat.Primes) : R.F p →+* R.F p
  fixed (p) (x) (hx : x ∈ (R.paletteF p).live u) :
    adjust p x = x
  arch (x y) (hx : x ∈ R.paletteReal.live t) (hy : y ∈ R.paletteReal.live u) :
    Commute x y
  fin (p) (x y) (hx : x ∈ (R.paletteFPlus p).live t)
    (hy : y ∈ (R.paletteFPlus p).live u) : Commute x (adjust p y)
  arch_tracks (f) (hf : f ∈ S) (y) (hy : y ∈ R.paletteReal.live u) :
    Commute (End.of f.arch) y
  fin_tracks (f) (hf : f ∈ S) (p) (y) (hy : y ∈ (R.paletteFPlus p).live u) :
    Commute (End.of (f.adic p)) (R.fc p (adjust p y))

private theorem fresh_axis (B : Set ℝ) (hB : B.Countable) :
    ∃ z : ℝ, z ≠ 0 ∧ z ∉ B ∧ ∀ t, z ∉ physical t := by
  obtain ⟨x, hx⟩ : ∃ x, -Real.exp x ∉ B := by
    by_contra! hall
    exact Set.not_countable_univ <|
      (hB.preimage (neg_injective.comp Real.exp_injective)).mono (fun x _ ↦ hall x)
  have hn : -Real.exp x < 0 := neg_lt_zero.mpr (Real.exp_pos _)
  refine ⟨_, hn.ne, hx, fun t h ↦ ?_⟩
  rw [physical_eq_image] at h
  obtain ⟨y,-,he⟩ := h
  exact hn.not_ge (he ▸ (Real.exp_pos y).le)

/-- For prescribed S (countably many background endomorphisms),
the external u need only avoid a countable set of additional
names, beyond disjointness from t. -/
private theorem exists_swap (S : Set (R.W ⟶ R.W)) (cS : S.Countable)
    (iS : ∀ f ∈ S, f.Integral) :
    ∃ s : Set ℝ, s.Countable ∧ ∀ t u : Set ℝ,
      Disjoint t u → Disjoint s u → Nonempty (Swap R S t u) := by
  classical
  have := cS.to_subtype
  choose B cB hB using fun f : S ↦ R.safe f.val (iS _ f.prop)
  let union := ⋃ f, B f
  have cu : union.Countable := Set.countable_iUnion cB
  obtain ⟨z,z0,zB,zph⟩ := fresh_axis union cu
  obtain ⟨g,hg⟩ := R.axis_surjective (Equiv.swap 0 z)
  refine ⟨realAxis ⁻¹' union, cu.preimage realAxis.injective, ?_⟩
  intro t u dtu dsu
  have du : Disjoint (physical u) union := by
    rw [physical_eq_image]
    exact Set.disjoint_image_left.mpr dsu.symm
  have dz : Disjoint (insert z (physical u)) union :=
    Set.disjoint_insert_left.mpr ⟨zB, du⟩
  have dp : Disjoint (insert 0 (physical t)) (insert z (physical u)) := by
    rw [Set.disjoint_insert_left, Set.disjoint_insert_right]
    exact ⟨by simp [z0.symm], zph t, physical_disjoint dtu⟩
  have fixed (x : ℝ) (hx : x ∈ physical u) : R.axis g x = x := by
    rw [hg]
    exact Equiv.swap_apply_of_ne_of_ne
      (ne_of_mem_of_not_mem hx (zero_notMem_physical u)) (ne_of_mem_of_not_mem hx (zph u))
  have moved : R.axis g '' insert 0 (physical u) ⊆ insert z (physical u) := by
    rintro _ ⟨x,hx,rfl⟩
    rcases hx with h | h
    · rw [h, hg, Equiv.swap_apply_left]
      exact Set.mem_insert _ _
    · rw [fixed x h]
      exact Set.mem_insert_of_mem _ h
  have adj (p : Nat.Primes) {y : R.F p} (hy : y ∈ (R.paletteFPlus p).live u) :
      move R p g y ∈ R.Fsupport p (insert z (physical u)) :=
    R.Fsupport_mono p moved (move_mem R p g (R.FsupportPlus_le p _ hy))
  exact ⟨{
    adjust p := move R p g
    fixed p _ hx := move_fixed R p g fixed hx
    arch _ _ hx hy := R.paletteReal.live.commute dtu _ hx _ hy
    fin p _ _ hx hy := R.Fsupport_comm p dp (R.FsupportPlus_le p _ hx) (adj p hy)
    arch_tracks f hf y hy :=
      (hB ⟨f,hf⟩ _ (du.mono_right (Set.subset_iUnion B _))).1 y hy
    fin_tracks f hf p y hy :=
      (hB ⟨f,hf⟩ _ (dz.mono_right (Set.subset_iUnion B _))).2 p _ (adj p hy)
  }⟩

/-! ## Ticket for an external factor -/

open Lambda Log P3.Vol

variable {R} {X Y Z : Raw R.A}
  {ι κ υ : Type} [Fintype ι] [Fintype κ] [Fintype υ]
  [Unique ι] [Unique κ] [Unique υ]

attribute [local irreducible] SharedCat.Adic.Hat SharedCat.Frac.functor

public section

/-- Entry of a column of a rank-one frame, as local operator. -/
@[expose] def note (a : Frame X ι) (v : Place ℚ) (i : X.shape) :
    R.W.realize v ⟶ R.W.realize v :=
  match v with
  | .infinite _ => ((a.arch.col default).matrix i ()).asHom.hom
  | .finite p => (R.fc p (((a.fin p).col default).matrix i ())).coeHom

omit [R.World] in
theorem Tensor.note_tensor {a : Frame X ι} {b : Frame Y κ} {c : Frame Z υ}
    {e} (h : Tensor a b c e) (v : Place ℚ) (i j) :
    note c v (e (i,j)) = note b v j ≫ note a v i := by
  cases v
  · simp only [note, h.fin, map_mul]
    rfl
  · simp only [note, h.arch]
    rfl

end

-- Read a unit-source raw frame identity entrywise.
private lemma bend {D C : Type*} [Ring D] [Category* C] [Preadditive C]
    {W : C} {ι : Type} [Fintype ι] [Unique ι]
    {U Y : Raw D} (f : Graph.Fixture ι U Y)
    (z : U.shape) (hz : ∀ i, i = z) (hone : U.proj z z = 1)
    (ρ : D →+* End W) :
    let b := fun i ↦ (ρ ((f.col default).matrix i z)).coeHom
    let r := fun j ↦ (ρ ((f.row default).matrix z j)).coeHom
    (∀ i j, r j ≫ b i = (ρ (Y.proj i j)).coeHom) ∧
      ∑ i, b i ≫ r i = 𝟙 _ := by
  dsimp only
  constructor
  · intro i j
    have h := f.total
    rw [Fintype.sum_unique] at h
    have e := congrArg (fun g ↦ Proj.Hom.matrix g i j) h
    beta_reduce at e
    rw [Proj.Hom.matrix_comp, Proj.Hom.matrix_id, Matrix.mul_apply,
      Fintype.sum_eq_single z (fun k hk ↦ (hk (hz k)).elim)] at e
    rw [← e, map_mul]
    rfl
  · have e := congrArg (fun g ↦ Proj.Hom.matrix g z z) (f.col_row_self default)
    beta_reduce at e
    rw [Proj.Hom.matrix_comp, Proj.Hom.matrix_id, Matrix.mul_apply, hone] at e
    have h := congrArg ρ e
    simp only [map_sum, map_mul, map_one] at h
    exact h

namespace Swap

variable {S : Set (R.W ⟶ R.W)} {t u : Set ℝ} (σ : Swap R S t u)
  (b : Frame Y κ)

private def hit (σ : Swap R S t u) (p : Nat.Primes) : R.F p →+* End (R.W.adic p) :=
  (R.fc p).comp (σ.adjust p)

-- External token. Note the adjusted finite coefficients.
private def ticket (σ : Swap R S t u) (b : Frame Y κ) : Token Y.shape R.W where
  mat i j := (R.W.actA (Y.proj i j)).coeHom
  col
  | .infinite _, i => ((b.arch.col default).matrix i ()).asHom.hom
  | .finite p, i => (σ.hit p (((b.fin p).col default).matrix i ())).coeHom
  row
  | .infinite _, j => ((b.arch.row default).matrix () j).asHom.hom
  | .finite p, j => (σ.hit p (((b.fin p).row default).matrix () j)).coeHom

private lemma hit_proj (p : Nat.Primes) (hb : b.Support u) (i j : Y.shape) :
    (σ.hit p ((Y.finite p).proj i j)).coeHom = ((σ.ticket b).mat i j).adic p := by
  have h : R.W.aAQ (Y.proj i j) ∈ R.aqSupport (physical u) := hb.obj i j
  change (R.fc p (σ.adjust p (R.af p (R.W.aAQ (Y.proj i j))))).coeHom = _
  rw [σ.fixed p _ ((R.af_mem_Fsupport p _).mpr h), R.fc_af, Lat.actAQ_aAQ]
  rfl

private lemma valid (hb : b.Support u) : (σ.ticket b).Valid := by
  have h (v : Place ℚ) :
      let a := σ.ticket b
      (∀ i j, a.row v j ≫ a.col v i = (a.mat i j).realize v) ∧
      ∑ i, a.col v i ≫ a.row v i = 𝟙 _ := by
    have proj1 : (Raw.unit R.A).proj () () = 1 := rfl
    cases v with
    | infinite _ =>
      have e : (Raw.unit R.A).real.proj () () = 1 := by
        change R.W.archAQ (R.W.aAQ ((Raw.unit R.A).proj () ())) = _
        rw [proj1, map_one, map_one]
      exact bend b.arch () (fun _ ↦ rfl) e ((Ban.forget ℝ _).mapEndRingHom _)
    | finite p =>
      have e : ((Raw.unit R.A).finite p).proj () () = 1 := by
        change R.af p (R.W.aAQ ((Raw.unit R.A).proj () ())) = _
        rw [proj1, map_one, map_one]
      have hv := bend (b.fin p) () (fun _ ↦ rfl) e (σ.hit p)
      exact ⟨fun i j ↦ (hv.1 i j).trans (σ.hit_proj b p hb i j), hv.2⟩
  exact ⟨fun v ↦ (h v).1, fun v ↦ (h v).2⟩

private lemma clear (p : Nat.Primes) (x : R.F p) : ClearAdic R.W p (σ.hit p x).coeHom := by
  obtain ⟨k, hk⟩ := (R.tower p).clear (σ.adjust p x)
  have h := (R.fc_mem_iff_factors p _).mp hk
  rw [map_nsmul] at h
  exact ⟨_, pow_pos p.prop.pos k, h⟩

private lemma audible (hb : b.Support u) (mb : b.Mild) :
    Voice.Audible ⟨_, σ.ticket b⟩ where
  valid := σ.valid b hb
  integral i j := R.W.integral_actA _
  arch x := by
    rintro ⟨i, rfl | rfl⟩
    · exact mb.col _ _ _
    · exact mb.row _ _ _
  adic p x := by
    rintro ⟨i, rfl | rfl⟩ <;> exact σ.clear _ _

private lemma tracks (hb : b.Support u) (f : R.W ⟶ R.W) (hf : f ∈ S) :
    (σ.ticket b).Tracks (σ.ticket b) f where
  col v j := by
    cases v
    · exact (σ.fin_tracks f hf _ _ (hb.fcol _ _ _ _)).eq.symm
    · exact congrArg (fun a ↦ a.asHom.hom) (σ.arch_tracks f hf _ (hb.acol _ _ _)).eq.symm
  row v j := by
    cases v
    · exact (σ.fin_tracks f hf _ _ (hb.frow _ _ _ _)).eq.symm
    · exact congrArg (fun a ↦ a.asHom.hom) (σ.arch_tracks f hf _ (hb.arow _ _ _)).eq.symm

private lemma comm {a : Frame X ι} (ha : a.Support t) (hb : b.Support u) (v i j) :
    note a v i ≫ (σ.ticket b).col v j = (σ.ticket b).col v j ≫ note a v i := by
  cases v
  · exact ((σ.fin _ _ _ (ha.fcol _ _ _ _) (hb.fcol _ _ _ _)).map (R.fc _)).eq.symm
  · exact congrArg (fun c ↦ c.asHom.hom)
      (σ.arch _ _ (ha.acol _ _ _) (hb.acol _ _ _)).eq.symm

end Swap

/-- For any condition holding for fresh voices,
we can reserve a countable set of axes to ensure that
(for frames as in external-factor lemma)
we can play a ticket satisfying that condition.
It agrees arithmetically with the external idempotent,
and its local columns commute with the other factor's columns. -/
public theorem ticket_for (Good : Voice R.W → Prop)
    (hg : ∀ᶠ v in fresh R.W, Good v) :
    ∃ s : Set ℝ, s.Countable ∧
      ∀ {ι κ : Type} [Fintype ι] [Fintype κ] [Unique ι] [Unique κ]
        {X Y : Raw R.A} {a : Frame X ι} {b : Frame Y κ} {t u},
        a.Support t → b.Support u → b.Mild → Disjoint t u → Disjoint s u →
        ∃ q : Token Y.shape R.W,
          Good ⟨_, q⟩ ∧
          (∀ j l, q.mat l j = (R.W.actA (Y.proj l j)).coeHom) ∧
          (∀ v i j, note a v i ≫ q.col v j = q.col v j ≫ note a v i) := by
  obtain ⟨S,cS,iS,hS⟩ := eventually_fresh.mp hg
  obtain ⟨s,hs,hswap⟩ := exists_swap R S cS iS
  refine ⟨s,hs,?_⟩
  intro ι κ _ _ _ _ X Y a b t u ha hb mb dtu dsu
  obtain ⟨σ⟩ := hswap t u dtu dsu
  exact ⟨σ.ticket b, hS _ (σ.audible b hb mb) (σ.tracks b hb), fun _ _ ↦ rfl,
    σ.comm b ha hb⟩

end BSD.P4.EchoChamber

end
end OAI.NumberTheory.BirchSwinnertonDyer
