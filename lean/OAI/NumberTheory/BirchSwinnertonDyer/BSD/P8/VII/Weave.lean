module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Descent
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Shape
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.Rank
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.VII.Regular
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EmpyreanKummer
import OAI.NumberTheory.BirchSwinnertonDyer.ModLev

/-!
# From the Selmer bound to the point lattice
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII

open Common CategoryTheory _root_.Function Function BSDSpec.P8.VII

section

variable {M N : Type} [AddCommGroup M] [AddCommGroup N]

lemma onto_project : Surjective (project (M := M)) :=
  QuotientAddGroup.mk'_surjective _

lemma zero_project (x : M) :
    project x = 0 ↔ x ∈ Submodule.torsion ℤ M :=
  QuotientAddGroup.eq_zero_iff _

lemma rank_project (M : Type) [AddCommGroup M] :
    Module.finrank ℤ (ModTorsion M) = Module.finrank ℤ M :=
  finrank_quotient_eq_of_le_torsion le_rfl

scoped instance [Module.Finite ℤ M] : Module.Finite ℤ (ModTorsion M) :=
  .of_surjective project.toIntLinearMap onto_project

scoped instance : IsAddTorsionFree (ModTorsion M) := by
  change IsAddTorsionFree (M ⧸ Submodule.torsion ℤ M)
  rw [← Module.isTorsionFree_int_iff_isAddTorsionFree]
  exact Submodule.QuotientTorsion.instIsTorsionFree

lemma map_project (f : M →+ N) (x) :
    ModTorsion.map f (project x) = project (f x) := rfl

lemma map_project_injective (f : M →+ N) (h : Injective f) :
    Injective (ModTorsion.map f) := by
  rw [injective_iff_map_eq_zero]
  rintro x
  obtain ⟨x, rfl⟩ := onto_project x
  rw [map_project, zero_project, zero_project]
  simp only [Submodule.mem_torsion_iff, Submonoid.smul_def, ← map_zsmul, map_eq_zero_iff f h]
  exact id

lemma through_project [IsAddTorsionFree N] (f : M →+ N) :
    ∃ l, AddMonoidHom.comp l project = f := by
  refine ⟨QuotientAddGroup.lift _ f (fun x hx => ?_), rfl⟩
  obtain ⟨⟨n, hn⟩, h : n • x = 0⟩ := (Submodule.mem_torsion_iff (R := ℤ) x).mp hx
  exact (smul_eq_zero.mp ((map_zsmul f n x).symm.trans (by rw [h, map_zero]))).resolve_left
    (nonZeroDivisors.ne_zero hn)

lemma divide_project [Module.Finite ℤ M] (n : ℕ)
    (h : Injective fun x : M => n • x) {x : M} (hx : project x = 0) :
    ∃ y, n • y = x ∧ project y = 0 := by
  have := finite_torsion M
  let f (x : Submodule.torsion ℤ M) := n • x
  have hf : Injective f := fun _ _ e => Subtype.ext (h congr($(e).val))
  obtain ⟨y, hy⟩ := Finite.surjective_of_injective hf ⟨x, (zero_project x).mp hx⟩
  exact ⟨y.val, congr($(hy).val), (zero_project _).mpr y.property⟩

lemma Acts.down {G : Type} [Group G] {u : G → M →+ M} (h : Acts u) :
    Acts (fun g => ModTorsion.map (u g)) where
  binary := h.binary
  one x := by
    obtain ⟨x, rfl⟩ := onto_project x
    rw [map_project, h.one]
  mul g j x := by
    obtain ⟨x, rfl⟩ := onto_project x
    rw [map_project, map_project, map_project, h.mul]

lemma Acts.lift_eigen {G : Type} [Group G] [Fintype G] {u : G → M →+ M} (h : Acts u)
    [Module.Finite ℤ M] (d : TwoClean M)
    {χ} {m} (hm : m ∈ eigen (fun g => ModTorsion.map (u g)) χ) :
    ∃ x ∈ eigen u χ, project x = m := by
  classical
  obtain ⟨x, rfl⟩ := onto_project m
  have hi : Injective (fun x : M => Nat.card G • x) := by
    obtain ⟨i, e⟩ := h.binary.card
    rw [e]
    clear e
    induction i with
    | zero => intro y z; simp
    | succ i ih =>
      rw [pow_succ]
      intro y z
      dsimp only
      rw [mul_smul, mul_smul]
      exact fun e => NoP.injective (p := two) d (ih e)
  have hk : Intertwines u (fun g => ModTorsion.map (u g)) project := fun _ _ => rfl
  have ht : project (sweep u χ x - Nat.card G • x) = 0 := by
    rw [map_sub, map_nsmul, hk.sweep, sweep_eigen _ hm, _root_.ite_eq_left rfl, sub_self]
  obtain ⟨t, he, h0⟩ := divide_project _ hi ht
  have e : Nat.card G • (x+t) = sweep u χ x := by rw [smul_add, he]; abel
  refine ⟨x+t, fun g => hi ?_, by rw [map_add, h0, add_zero]⟩
  dsimp only
  rw [← map_nsmul, smul_comm (Nat.card G), e]
  exact h.sweep_mem χ x g

end

variable {K : Type} [Field K] [NumberField K] [Places K] (A : AV K)

abbrev Grid := ModTorsion (A.pts K)

structure Sharp : Prop where
  dry : Dry A
  vanishes : NoP A.Sha two

variable {A}

attribute [local instance] AV.fg

def gridMap (h : Dry A) : Grid A →+ S₂ A :=
  QuotientAddGroup.lift _ (A.selKummer 2) fun x hx => by
    obtain ⟨y, e, -⟩ := divide_project 2 (NoP.injective (p := two) h)
      ((zero_project x).mpr hx)
    exact (A.selKummer_eq_zero 2 x).mpr ⟨y, e⟩

lemma gridMap_project (h : Dry A) (x) : gridMap h (project x) = A.selKummer 2 x := rfl

lemma gridMap_kernel (h : Dry A) (x) :
    gridMap h x = 0 ↔ ∃ y, (2 : ℕ) • y = x := by
  constructor
  · obtain ⟨x, rfl⟩ := onto_project x
    rw [gridMap_project, GS.selKummer_eq_zero]
    rintro ⟨y, rfl⟩
    exact ⟨project y, (map_nsmul project 2 y).symm⟩
  · rintro ⟨y, rfl⟩
    rw [map_nsmul]
    exact A.smul_selLev 2 _

lemma sharp_iff (d : Dry A) : Sharp A ↔ Surjective (A.selKummer 2) := by
  constructor
  · intro h y
    exact (A.exact_selKummer_lev 2 y).mp
      (Subtype.ext (h.vanishes _ (A.selObsLev 2 y).property))
  · intro h
    refine ⟨d, fun x hx => ?_⟩
    obtain ⟨y, hy⟩ := A.surjective_selObsLev 2 ⟨x, hx⟩
    have hz := (A.exact_selKummer_lev 2 y).mpr (h y)
    rw [hy] at hz
    exact congr($(hz).val)

lemma Sharp.onto (s : Sharp A) : Surjective (gridMap s.dry) := by
  intro x
  obtain ⟨y, rfl⟩ := (sharp_iff s.dry).mp s x
  exact ⟨project y, rfl⟩

lemma Sharp.card (s : Sharp A) : Nat.card (S₂ A) = 2 ^ A.rank :=
  A.card_selLev_noprimary two s.dry s.vanishes

lemma Sharp.rank (s : Sharp A) (h : Nat.card (S₂ A) = 2) : A.rank = 1 :=
  pow_right_strictMono₀ (by decide : 1 < (2 : ℕ)) |>.injective
    (s.card.symm.trans (h.trans (pow_one 2).symm))

variable (A) (F : Type) [Field F] [NumberField F] [Algebra K F]

variable {A F}

local notation "J" => upper A F
local notation "W" => Weil F A
local notation "G" => Gal(F/K)

variable (A F) in
abbrev ePts : (W).pts K ≃+ (J).pts F :=
  (J).resPts K

variable (A) in
abbrev conjug (g : G) : (J).pts F →+ (J).pts F :=
  A.toGS.mapPts g.toAlgHom

variable (A) in
abbrev move (g : G) : Grid J →+ Grid J :=
  ModTorsion.map (conjug A g)

omit [Places K] in
lemma ePts_label (g : G) (x) :
    ePts A F (uPts A g x) = conjug A g (ePts A F x) :=
  A.resPts_resLabel g x

omit [NumberField K] [Places K] [NumberField F] in
lemma conjugActs (A : AV K) (b : Binary G) : Acts (conjug A (F := F)) where
  binary := b
  one x := one_smul G (show A.pts F from x)
  mul g j x := mul_smul g j (show A.pts F from x)

variable [Places F]

omit [NumberField K] [Places K] [Algebra K F] in
private lemma feeds
    {a b : K →+* F} (j : F →+* F) (e : j.comp a = b) (x : A.pt a) :
    A.feed d₂ j e ((A.bc a).selKummer 2 x).val =
    ((A.bc b).selKummer 2 (A.map j e x)).val := by
  subst b
  exact congrArg Subtype.val ((A.bc a).selBc_selKummer j 2 x)

variable [IsGalois K F]

namespace Ray
variable (h : Ray A F)
include h

lemma bound : LineBound (move A) (sway A) (gridMap h.dryF) where
  lattice := (conjugActs A h.b).down
  sel := selActs A h.b
  two := (J).smul_selLev 2
  action g x := by
    obtain ⟨x, rfl⟩ := onto_project x
    rw [move, map_project, gridMap_project, gridMap_project]
    exact Subtype.ext (feeds g.toAlgHom.toRingHom g.toAlgHom.comp_algebraMap x).symm
  kernel := gridMap_kernel h.dryF
  card_fixed := h.fixed_card

end Ray

variable {χ : BSDSpec.P8.VII.Char Gal(F/K)} (T : Form A χ)

namespace Form

def point : T.B.pts K →+ (J).pts F :=
  (ePts A F).toAddMonoidHom.comp (T.β.onPts K)

def thread : Grid T.B →+ Grid J := ModTorsion.map T.point

omit [Places K] [Places F] [IsGalois K F] in
lemma point_eq (x) :
    T.point x = T.φ.hom.onBase (T.B.map (algebraMap K F) rfl x) :=
  T.resPts_β x

omit [Places K] [Places F] in
lemma thread_injective : Injective T.thread :=
  map_project_injective T.point ((ePts A F).injective.comp (T.β_injective (RingHom.id K)))

lemma thread_range (h : Ray A F) :
    T.thread.range = eigen (move A) χ := by
  have onPt (x : (W).pts K) :
      (∃ y, T.β.onPts K y = x) ↔ ePts A F x ∈ eigen (conjug A) χ := by
    rw [mem_eigen]
    simp_rw [← ePts_label, ← map_zsmul, (ePts A F).injective.eq_iff]
    constructor
    · rintro ⟨y, rfl⟩ g
      exact T.β_label_app (RingHom.id _) _ _
    exact T.β_range (RingHom.id _)
  apply SetLike.ext
  intro x
  constructor
  · rintro ⟨y, rfl⟩
    obtain ⟨y, rfl⟩ := onto_project y
    have hy := (onPt _).mp ⟨y, rfl⟩
    exact (show Intertwines (conjug A) (move A) project from fun _ _ => rfl).eigen hy
  · intro hx
    obtain ⟨x, hxr, rfl⟩ := (conjugActs A h.b).lift_eigen h.dryF hx
    obtain ⟨x, rfl⟩ := (ePts A F).surjective x
    obtain ⟨y, rfl⟩ := (onPt x).mpr hxr
    exact ⟨project y, rfl⟩

end Form

section

variable (A F)

/-- Selmer line retailed to every sign form; all their Kummer maps onto. -/
structure Woven : Prop extends Ray A F where
  formSharp : ∀ {χ : BSDSpec.P8.VII.Char Gal(F/K)} (T : Form A χ), Sharp T.B

end

namespace Woven

variable (w : Woven A F)
include w

lemma formRank : T.B.rank = 1 :=
  (w.formSharp T).rank (w.toRay.form_card T)

lemma axes : ∃ Q : Char G → Grid J, Axes (move A) Q := by
  suffices ∀ χ : Char G, ∃ q : Grid J,
      AddSubgroup.zmultiples q = eigen (move A) χ ∧ q ≠ 0 by
    choose Q hQ using this
    exact ⟨Q, hQ⟩
  intro χ
  obtain ⟨T⟩ := exists_form A χ
  let b := Module.finBasisOfFinrankEq ℤ (Grid T.B) ((rank_project _).trans (w.formRank T))
  refine ⟨T.thread (b 0), ?_, (map_ne_zero_iff _ T.thread_injective).mpr (b.ne_zero 0)⟩
  rw [← T.thread_range w.toRay]
  apply le_antisymm
  · exact AddSubgroup.zmultiples_le.mpr ⟨_, rfl⟩
  rintro _ ⟨x, rfl⟩
  have h : _ • b 0 = x := (Fin.sum_univ_one _).symm.trans (b.sum_repr x)
  exact ⟨_, (map_zsmul T.thread _ _).symm.trans (congrArg T.thread h)⟩

lemma full : Full (move A) (sway A) (gridMap w.toRay.dryF) :=
  w.toRay.bound.full_of_axes w.axes.choose_spec

lemma rank : (J).rank = Module.finrank K F :=
  (rank_project _).symm.trans (w.full.rank.trans (IsGalois.card_aut_eq_finrank K F))

lemma lattice : Lattice (move A (F := F)) :=
  w.full.assertions w.axes.choose_spec

lemma test (l : (J).pts F →+ ℤ_[2]) (x : A.pts K)
    (h : IsUnit (l (A.map (algebraMap K F) rfl x))) :
    ∃ L, L.comp project = l ∧ Test (move A) L := by
  obtain ⟨L, rfl⟩ := through_project l
  let y : (J).pts F := A.map (algebraMap K F) rfl x
  refine ⟨L, rfl, w.full.test L (project y) (fun g => ?_) h⟩
  exact congrArg (project (M := (J).pts F)) (A.smul_extend g x)

lemma upperSharp : Sharp J := by
  rw [sharp_iff w.toRay.dryF]
  intro y
  obtain ⟨x, rfl⟩ := w.full.onto y
  obtain ⟨x, rfl⟩ := onto_project x
  exact ⟨x,rfl⟩

end Woven

namespace Ray

variable (h : Ray A F)
include h

lemma stitch_thread (x : T.B.pts K) :
    gridMap h.dryF (T.thread (project x)) = T.climb (T.B.selKummer 2 x) := by
  rw [Form.thread, map_project, gridMap_project, T.point_eq]
  have e := T.B.selBc_selKummer (algebraMap K F) 2 x
  exact (GS.onSel_selKummer _ 2 T.φ.hom _).symm.trans
    (congrArg (T.φ.hom.onSel d₂) e.symm)

/-- A normal generator modulo two, witnessed by trace. -/
def Signal (x : Grid J) : Prop :=
  sweep (sway A) 1 (gridMap h.dryF x) ≠ 0

lemma signal_if (x : (J).pts F)
    (hu : ¬∃ y, (2 : ℕ) • y = sweep (conjug A) 1 x) :
    h.Signal (project x) := by
  rw [Signal, ← h.bound.action.sweep,
    ← (show Intertwines (conjug A) (move A) project from fun _ _ => rfl).sweep]
  rwa [gridMap_project, Ne, GS.selKummer_eq_zero]

variable {h} {x : Grid (upper A F)}

lemma Signal.full (s : h.Signal x) : Full (move A) (sway A) (gridMap h.dryF) :=
  h.bound.full_of_trace s

lemma Signal.normal (s : h.Signal x) : NormalAt (move A (F := F)) 2 x :=
  s.full.normal_two s

lemma Signal.outside (s : h.Signal x) (e : Even (Nat.card G)) : x ∉ E (move A (F := F)) :=
  h.bound.outside s e

lemma woven_of_full (f : Full (move A) (sway A) (gridMap h.dryF)) : Woven A F where
  toRay := h
  formSharp {χ} T := by
    classical
    obtain ⟨x, hx⟩ := f.trace
    have hy := h.bound.lattice.sweep_mem χ x
    rw [← T.thread_range h] at hy
    obtain ⟨t, ht⟩ := hy
    obtain ⟨t, rfl⟩ := onto_project t
    rw [← sweep_eq_one χ (h.bound.two _), ← h.bound.action.sweep, ← ht,
      h.stitch_thread] at hx
    have hn : T.B.selKummer 2 t ≠ 0 := fun e => hx ((congrArg _ e).trans (map_zero _))
    have := Nat.finite_of_card_ne_zero (show Nat.card (S₂ T.B) ≠ 0 by rw [h.form_card]; decide)
    let := Fintype.ofFinite (S₂ T.B)
    rw [sharp_iff (T.dry h.dryW)]
    intro z
    have hz : z ∈ ({T.B.selKummer 2 t, 0} : Finset _) := by
      rw [Finset.eq_univ_of_card {T.B.selKummer 2 t, 0}]
      · exact Finset.mem_univ _
      · rw [← Nat.card_eq_fintype_card, h.form_card T]
        simp [hn]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl|rfl
    · exact ⟨_, rfl⟩
    · exact ⟨0, map_zero _⟩

lemma Signal.woven (s : h.Signal x) : Woven A F :=
  woven_of_full (h := h) s.full

end Ray

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII
