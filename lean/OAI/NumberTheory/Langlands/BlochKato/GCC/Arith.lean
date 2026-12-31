module

public import OAI.NumberTheory.Langlands.BlochKato.GCC.PALift
public import OAI.NumberTheory.Langlands.GeoAPI
public import OAI.NumberTheory.Langlands.RingFacts
public import OAI.NumberTheory.Langlands.GeoWeightsPurity
public import OAI.ArithmeticGeometry.Langlands.AvatarAPI.GlobalAPI
import OAI.NumberTheory.Langlands.BlochKato.GCC.Canopy
import OAI.NumberTheory.Langlands.BlochKato.GCC.Snow
import OAI.NumberTheory.Langlands.BlochKato.GCC.Porch.Lift
import OAI.NumberTheory.Langlands.BlochKato.GCC.Sable
import OAI.NumberTheory.Langlands.BlochKato.GCC.Eligible
import OAI.NumberTheory.Langlands.FRep.GeomRes
import OAI.NumberTheory.Langlands.FRep.SimpleBase

/-!
Arithmetic projective lifting via balancing canopy twists.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.GCC

open ArithmeticGeometry.Langlands

namespace Awning

open FRep Mirror

open scoped Classical in
def peak (m : Multiset ℤ) : ℤ :=
  if h : m.toFinset.Nonempty then m.toFinset.max' h else 0

lemma peak_top {m : Multiset ℤ} (h : 0 < m.card) :
    Mirror.Top (m.map (· + -peak m)) := by
  obtain ⟨i, hi⟩ := Multiset.card_pos_iff_exists_mem.mp h
  have nh : m.toFinset.Nonempty := ⟨_, Multiset.mem_toFinset.mpr hi⟩
  constructor
  · exact Multiset.mem_map.mpr ⟨peak m, Multiset.mem_toFinset.mp
      (by rw [peak, dite_eq_left nh]; exact Finset.max'_mem ..), add_neg_cancel _⟩
  · intro j hj
    obtain ⟨t, ht, rfl⟩ := Multiset.mem_map.mp hj
    rw [← sub_eq_add_neg, sub_nonpos, peak, dite_eq_left nh]
    exact Finset.le_max' _ _ (Multiset.mem_toFinset.mpr ht)

variable [PeriodRings] {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
  {T : FRep (QpBar p) (AbsGal F)}

open scoped Classical in
def shift (x : Sable 1 F) (y : Sable 1 (QpBar p)) (T : FRep (QpBar p) (AbsGal F))
    (τ : F →+* QpBar p) : ℤ :=
  if x.Pos y τ then - peak (T.ht τ) else peak ((T.ht τ).map (-·))

variable (x : Sable 1 F) (y : Sable 1 (QpBar p))

lemma balance [WeightConjugation] {ι : QpBar p ≃+* ℂ}
    (t : T.Geometric) (w : T.HasWeight ι 0) :
    LabelBalanced (shift x y T) 0 := by
  intro i τ υ h
  have opp := x.opposite y (by decide) i h
  have neg : T.ht υ = (T.ht τ).map (-·) := by simpa using t.weight_conjugate w i h
  classical
  by_cases hp : x.Pos y τ <;> simp [shift, opp, hp, neg, Multiset.map_map]

lemma canopy [GeoAPI] (t : T.Geometric) (d : 0 < T.dim)
    {L : FRep (QpBar p) (AbsGal F)} (l : L.Geometric)
    (h : ∀ τ, L.ht τ = {shift x y T τ}) :
    Canopy (T.tensor L) := by
  refine ⟨t.tensor l, fun τ => ?_⟩
  rw [(t.tensor l).ht_dual]
  have e : (T.tensor L).ht τ = (T.ht τ).map (· + shift x y T τ) := by
    rw [t.ht_tensor l, h]
    simp
  have c : 0 < (T.ht τ).card := by rwa [t.ht_card]
  classical
  rw [e, shift]
  split
  · exact Or.inl (peak_top c)
  · right
    simpa only [Multiset.map_map, Function.comp_def, neg_add] using
      peak_top (m := (T.ht τ).map (-·)) (by rwa [Multiset.card_map])

end Awning

open FRep

variable [PeriodRings] [GeoAPI] {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
variable {T X : FRep (QpBar p) (AbsGal F)}

lemma Canopy.of_iso (e : X.Iso T) (h : Canopy T) : Canopy X := by
  refine ⟨e.geometric_iff.mpr h.1, fun τ => ?_⟩
  rw [e.ht, e.dual.ht]
  exact h.2 τ

lemma Canopy.galRes (h : Canopy X) {E : Type} [Field E] [NumberField E] (f : ClosureHom F E) :
    Canopy (X.galRes f) := by
  refine ⟨h.1.galRes f, fun τ => ?_⟩
  rw [← galRes_dual, h.1.ht_galRes, h.1.dual.ht_galRes]
  exact h.2 _

lemma Awning.place [WeightConjugation] [LocalWDData] [AvatarAPI] {ι : QpBar p ≃+* ℂ}
    (x : Sable 1 F) (t : T.Geometric) (w : T.HasWeight ι 0) (d : 0 < T.dim) :
    ∃ χ : AbsGal F →* QpBar p, (line χ).Geometric ∧ Canopy (T.tensor (line χ)) := by
  obtain ⟨y⟩ := (inferInstance : Nonempty (Sable 1 (QpBar p)))
  obtain ⟨L, l, n, h⟩ := AvatarAPI.exists_line (Awning.balance x y t w)
  have e : (line L.det).Iso L := (iso_line n).symm
  have m := e.geometric_iff.mpr l
  exact ⟨L.det, m, Awning.canopy x y t d m (e.ht.symm ▸ h)⟩

lemma Awning.rescue [PeriodRingFacts] {d : ℕ} (dpos : 0 < d) (dimX : 0 < X.dim)
    (c : X.IsContinuous) (r : X.FinitelyRamified) (t : (X.linHom X).Geometric)
    {χ : AbsGal F →* QpBar p} (l : (line χ).Geometric)
    (h : Canopy ((X.tensorPower d).tensor (line χ))) :
    ∃ (E : Type) (_ : Field E) (_ : NumberField E) (f : ClosureHom F E)
      (ψ : AbsGal E →* QpBar p), ((X.galRes f).twist ψ).Geometric := by
  obtain ⟨E, _, _, f, ψ, a, b, s⟩ :=
    Porch.root_char dpos χ ((isContinuous_line_iff χ).mp l.isContinuous)
  have fin : (line ψ).FinitelyRamified := by
    refine ((l.galRes f).finitelyRamified).of_ker_le (fun g hg => ?_)
    change (line χ).ρ (f.galMap g) = 1 at hg
    have e : χ (f.galMap g) = 1 := by
      apply (mul_one (χ (f.galMap g))).symm.trans
      exact DFunLike.congr_fun hg (1 : QpBar p)
    change (line ψ).ρ g = 1
    refine LinearMap.ext fun x => ?_
    rw [ρ_line_apply, s g e, one_mul]; rfl
  refine ⟨E, _, inferInstance, f, ψ, GCC.root dpos dimX ((c.galRes f).twist _ a)
    ((tensor_line ..).finitelyRamified_iff.mp ((r.galRes f).tensor fin)) ?_ ?_⟩
  · rw [end_twist, galRes, ← end_comp]
    exact t.galRes f
  · apply Canopy.of_iso (power_twist _ ψ d)
    rw [b, galRes, ← comp_tensorPower]
    exact h.galRes f

omit [PeriodRings] [GeoAPI] [NumberField F] in
lemma res_res_rep {E L : Type} [Field E] [Field L]
    {V : Type} [AddCommGroup V] [Module (QpBar p) V]
    (α : Representation (QpBar p) (AbsGal F) V) (g : ClosureHom E L) (f : ClosureHom F E) :
    α.comp (g.comp f).galMap.toMonoidHom =
      (α.comp f.galMap.toMonoidHom).comp g.galMap.toMonoidHom :=
  MonoidHom.ext fun x => congrArg α (g.comp_galMap_apply f x)

variable [PeriodRingFacts] [GeoWeightPurity] [WeightConjugation] [LocalWDData] [AvatarAPI]
variable (ι : QpBar p ≃+* ℂ)

include ι

lemma arith_twist (x : Sable 1 F) (d : 0 < X.dim)
    (c : X.IsContinuous) (r : X.FinitelyRamified) (det : X.det = 1)
    (h : Eligible (X.linHom X)) (fixed : EndFixed (X.linHom X).ρ) :
    ∃ (E : Type) (_ : Field E) (_ : NumberField E) (f : ClosureHom F E)
      (ψ : AbsGal E →* QpBar p), ((X.galRes f).twist ψ).Geometric := by
  obtain ⟨t, w, d'⟩ := Snow.zero ι d det h fixed
  obtain ⟨χ, l, a⟩ := Awning.place x t w d'
  exact Awning.rescue d d c r h.1 l a

public theorem arithProjective_of_hyp : ArithProjective p := by
  intro F _ _ V _ _ _ α h fixed all
  by_cases d : 0 < Module.finrank (QpBar p) V
  swap
  · have : Subsingleton V := Module.finrank_zero_iff.mp (Nat.eq_zero_of_not_pos d)
    refine ⟨F, _, inferInstance, .id F, Representation.trivial .., Eligible.of_openKer ?_, ?_⟩
    · exact openKer_iff_eventually.mpr (Filter.Eventually.of_forall fun _ => rfl)
    · exact MonoidHom.ext fun _ => Subsingleton.elim _ _
  obtain ⟨K, _, _, e, ⟨x⟩⟩ := Sable.exists_extension F 1
  obtain ⟨E, _, _, f, ρ, c, det, eq, le⟩ := Porch.lift d (all e).1 (h.galRes e).1.isContinuous
  let X := FRep.of ρ
  let a := f.comp e
  rw [← res_res_rep] at eq le
  have r : X.FinitelyRamified := (h.galRes a).1.finitelyRamified.of_ker_le le
  have hx : Eligible (X.linHom X) := by
    change Eligible (FRep.of (ρ.linHom ρ))
    rw [eq]; exact h.galRes a
  have fx : EndFixed (X.linHom X).ρ := by
    change EndFixed (ρ.linHom ρ)
    rw [eq]; exact all a
  obtain ⟨L, _, _, g, ψ, b⟩ := arith_twist (X := X) ι (x.map f.base) d c r det hx fx
  let Y := (X.galRes g).twist ψ
  let u := g.comp a
  have q : Y.ρ.linHom Y.ρ = α.comp u.galMap.toMonoidHom := by
    rw [end_twist_rep]
    rw [res_res_rep, ← eq, end_comp_rep]
    rfl
  refine ⟨L, _, inferInstance, u, Y.ρ, ⟨b, ?_⟩, q⟩
  refine (Snow.simple (X := Y) d ?_ ?_).semisimple
  · change (FRep.of (Y.ρ.linHom Y.ρ)).Semisimple
    rw [q]; exact (h.galRes u).2
  · change EndFixed (Y.ρ.linHom Y.ρ)
    rw [q]; exact all u

end OAI.NumberTheory.Langlands.BlochKato.GCC
