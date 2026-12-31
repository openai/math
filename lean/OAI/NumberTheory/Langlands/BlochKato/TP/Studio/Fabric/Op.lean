module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.OpBasic

/-!
# Descent to slots

* `Draft.op`: an operator defined on the base spaces with values in slots
  descends automatically through the same slot of the source.
* `Covers`: formal relation between cut sets when one slot maps to another
  at all twists.
* `Op.restrict`, `Op.cut`: operators on slots inherit to deeper slots.
  This uses the covering relation in the **target**, not the source.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric
open DC

variable {R D : Type} [Ring R] [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
variable {F G H I : Fabric R D} {K L M : Set D} {a b c d e r s t : D}

/-- A presentation of an operator by its action on the base spaces. -/
structure Draft (F G : Fabric R D) (K : Set D) (r : D) where
  map {d e : D} (h : d + r ≤ e) : (F.w d).cx ⟶d G.slot K e
  pre {a d e : D} (h : a ≤ d) (k : d + r ≤ e) (x : (F.w a).space) :
    (map k).f ⟨x,F.mono h x.2⟩ = (map ((add_le_add_left h _).trans k)).f x
  post {d e b : D} (h : d + r ≤ e) (k : e ≤ b) (x : (F.w d).space) :
    (G.up K k).f ((map h).f x) = (map (h.trans k)).f x

namespace Draft

variable (f : Draft F G K r)

theorem kills (h : d+r ≤ e) :
    ((F.den K d).inside (F.w d)).space ≤ LinearMap.ker (f.map h).f := by
  suffices aux : F.den K d ≤ (f.map h).ker.map (F.w d).incl by
    intro x hx
    obtain ⟨y,hy,hxy⟩ := aux (show x.val ∈ _ from hx)
    have : y = x := Subtype.ext hxy
    exact this ▸ (show y ∈ LinearMap.ker (f.map h).f from hy)
  refine F.den_le fun c hc hn x hx => ?_
  let k := sub_le_self d hn
  refine ⟨⟨x,F.mono k hx⟩, ?_, rfl⟩
  refine (f.pre k h ⟨x,hx⟩).trans ?_
  have l : d-c+r ≤ e-c := by
    rw [sub_add_eq_add_sub]
    exact sub_le_sub_right h _
  rw [← f.post l (sub_le_self _ hn)]
  exact (G.guard_mem hc hn).zero _ (sub_add_cancel _ _).le _

@[no_expose] def op (f : Draft F G K r) : Op F G K r where
  map h := DC.Sub.liftQ _ (f.map h) (f.kills h)
  pre h k := by
    ext x
    obtain ⟨x,rfl⟩ := F.rf_surj _ _ x
    exact f.pre h k x
  post h k := by
    ext x
    obtain ⟨x,rfl⟩ := F.rf_surj _ _ x
    exact f.post h k x

theorem op_rf (h : d+r ≤ e) (x : (F.w d).space) :
    (f.op.map h).f ((F.rf K d).f x) = (f.map h).f x := by rfl

end Draft

section
omit [IsOrderedAddMonoid D]

/-- Slot `K` maps naturally onto slot `L`, at every twist. -/
def Covers (F : Fabric R D) (K L : Set D) : Prop :=
  ∀ d, F.den K d ≤ F.den L d

theorem covers_subset (F : Fabric R D) (h : K ⊆ L) : F.Covers K L :=
  F.den_subset h

namespace Covers

theorem refl (F : Fabric R D) (K : Set D) : F.Covers K K := fun _ => le_rfl

theorem trans (h : F.Covers K L) (k : F.Covers L M) : F.Covers K M :=
  fun d => (h d).trans (k d)

theorem guard (h : F.Covers K L) (hg : F.Guard K c) : F.Guard L c :=
  ⟨hg.nonneg, fun d => (hg.le d).trans (h _)⟩

theorem ofGuards (h : ∀ c ∈ K, 0 ≤ c → F.Guard L c) : F.Covers K L :=
  fun d => F.den_le fun c hc hn => by simpa using (h c hc hn).le (d-c)

theorem singleton (hg : F.Guard L c) : F.Covers {c} L :=
  ofGuards (by simpa using fun _ : 0 ≤ c => hg)

theorem «to» (h : F.Covers K L) (d : D) : F.To K d L d := ⟨le_rfl, h d⟩

def map (h : F.Covers K L) (d : D) : F.slot K d ⟶d F.slot L d := (h.to d).map

theorem map_rf (h : F.Covers K L) (d : D) (x : (F.w d).space) :
    (h.map d).f ((F.rf K d).f x) = (F.rf L d).f x := rfl

theorem surj (h : F.Covers K L) (d : D) : Function.Surjective (h.map d).f := by
  intro x
  obtain ⟨x,rfl⟩ := F.rf_surj _ _ x
  exact ⟨_, h.map_rf _ x⟩

theorem map_self (h : F.Covers K K) (d : D) (x : F.slot K d) :
    (h.map d).f x = x := (h.to d).map_self x

theorem map_trans (h : F.Covers K L) (k : F.Covers L M) (d : D) (x : F.slot K d) :
    (k.map d).f ((h.map d).f x) = ((h.trans k).map d).f x :=
  (h.to d).map_trans (k.to d) x

theorem map_res (h : K ⊆ L) (d : D) :
    (F.covers_subset h).map d = F.res h d := rfl

end Covers
end

theorem Covers.map_up (h : F.Covers K L) (k : d ≤ e) (x : F.slot K d) :
    (h.map e).f ((F.up K k).f x) = (F.up L k).f ((h.map d).f x) := by
  obtain ⟨x,rfl⟩ := F.rf_surj _ _ x
  rfl

namespace Op

theorem ext_rf {f g : Op F G K r}
    (h : ∀ (d e : D) (k : d+r ≤ e) (x : (F.w d).space),
      (f.map k).f ((F.rf K d).f x) = (g.map k).f ((F.rf K d).f x)) :
    f = g := by
  ext d e k x
  obtain ⟨x,rfl⟩ := F.rf_surj _ _ x
  exact h d e k x

/-- Restriction/descend operator to a further quotient on target.
No condition on source. -/
@[no_expose] def restrict (f : Op F G K r) (h : G.Covers K L) : Op F G L r :=
  Draft.op {
    map {d e} k := (h.map e).comp ((f.map k).comp (F.rf K d))
    pre i k x := congrArg (h.map _).f (f.pre_apply i k ((F.rf K _).f x))
    post i k x := (h.map_up k _).symm.trans
      (congrArg (h.map _).f (f.post_apply i k ((F.rf K _).f x)))
  }

variable (f : Op F G K r)

theorem restrict_rf (h : G.Covers K L) (k : d+r ≤ e) :
    ((f.restrict h).map k).comp (F.rf L d) =
      (h.map e).comp ((f.map k).comp (F.rf K d)) := by rfl

theorem restrict_rf_apply (h : G.Covers K L) (k : d+r ≤ e) (x : (F.w d).space) :
    ((f.restrict h).map k).f ((F.rf L d).f x) =
      (h.map e).f ((f.map k).f ((F.rf K d).f x)) := by rfl

theorem restrict_map_apply (h : G.Covers K L) (i : F.Covers K L)
    (k : d+r ≤ e) (x : F.slot K d) :
    ((f.restrict h).map k).f ((i.map d).f x) =
      (h.map e).f ((f.map k).f x) := by
  obtain ⟨x,rfl⟩ := F.rf_surj _ _ x
  rw [i.map_rf, restrict_rf_apply]

theorem restrict_map (h : G.Covers K L) (i : F.Covers K L) (k : d+r ≤ e) :
    ((f.restrict h).map k).comp (i.map d) = (h.map e).comp (f.map k) :=
  Hom.ext_apply (f.restrict_map_apply h i k)

@[simp] theorem restrict_refl (h : G.Covers K K) : f.restrict h = f := by
  apply ext_rf; intros; rw [restrict_rf_apply, Covers.map_self]

@[simp] theorem restrict_restrict (h : G.Covers K L) (i : G.Covers L M) :
    (f.restrict h).restrict i = f.restrict (h.trans i) := by
  apply ext_rf; intros; simp only [restrict_rf_apply, Covers.map_trans]

theorem restrict_pay (k : r ≤ s) (h : G.Covers K L) :
    (f.pay k).restrict h = (f.restrict h).pay k := by rfl

@[simp] theorem restrict_zero (h : G.Covers K L) :
    (0 : Op F G K r).restrict h = 0 := by
  apply ext_rf; simp [restrict_rf_apply]

@[simp] theorem restrict_add (g : Op F G K r) (h : G.Covers K L) :
    (f+g).restrict h = f.restrict h + g.restrict h := by
  apply ext_rf; simp [restrict_rf_apply]

theorem restrict_comp (g : Op G H K s) (f : Op F G K r)
    (h : H.Covers K L) (i : G.Covers K L) :
    (g.comp f).restrict h = (g.restrict h).comp (f.restrict i) := by
  apply ext_rf
  intro d e k x
  simp only [restrict_rf_apply, comp_map', Hom.comp_f, LinearMap.comp_apply,
    restrict_map_apply]

@[simp] theorem restrict_id (h : F.Covers K L) :
    (id F K).restrict h = id F L := by
  apply ext_rf
  intros
  simp only [restrict_rf_apply, id_map, up_rf, Covers.map_rf]

@[simp] theorem restrict_one (h : F.Covers K L) :
    (1 : Op F F K 0).restrict h = 1 := restrict_id h

theorem restrict_mul (g f : Op F F K 0) (h : F.Covers K L) :
    (g*f).restrict h = g.restrict h * f.restrict h := by
  rw [mul_eq, mul_eq, restrict_pay, restrict_comp _ _ h h]

def restrictAdd (h : G.Covers K L) : Op F G K r →+ Op F G L r :=
  ⟨⟨fun f => f.restrict h, restrict_zero h⟩, fun _ _ => restrict_add ..⟩

@[simp] theorem restrictAdd_apply (h : G.Covers K L) : restrictAdd h f = f.restrict h := rfl

@[simp] theorem restrict_neg (h : G.Covers K L) : (-f).restrict h = -f.restrict h :=
  map_neg (restrictAdd h) f

theorem restrict_sum {ι : Type*} (v : Finset ι) (xs : ι → Op F G K r)
    (h : G.Covers K L) :
    (∑ i ∈ v, xs i).restrict h = ∑ i ∈ v, (xs i).restrict h :=
  map_sum (restrictAdd h) xs v

def restrictRing (h : F.Covers K L) : Op F F K 0 →+* Op F F L 0 where
  __ := restrictAdd h
  map_one' := restrict_one h
  map_mul' _ _ := restrict_mul ..

@[simp] theorem restrictRing_apply (h : F.Covers K L) (f : Op F F K 0) :
    restrictRing h f = f.restrict h := rfl

/-- Special case for subset. -/
abbrev cut (f : Op F G K r) (h : K ⊆ L) : Op F G L r :=
  f.restrict (G.covers_subset h)

theorem cut_res (h : K ⊆ L) (k : d+r ≤ e) :
    ((f.cut h).map k).comp (F.res h d) = (G.res h e).comp (f.map k) :=
  f.restrict_map (G.covers_subset h) (F.covers_subset h) k

theorem cut_res_apply (h : K ⊆ L) (k : d+r ≤ e) (x : F.slot K d) :
    ((f.cut h).map k).f ((F.res h d).f x) = (G.res h e).f ((f.map k).f x) :=
  f.restrict_map_apply (G.covers_subset h) (F.covers_subset h) k x

theorem cut_comp (g : Op G H K s) (f : Op F G K r) (h : K ⊆ L) :
    (g.comp f).cut h = (g.cut h).comp (f.cut h) :=
  restrict_comp _ _ _ _

theorem cut_cut (h : K ⊆ L) (k : L ⊆ M) :
    (f.cut h).cut k = f.cut (h.trans k) :=
  f.restrict_restrict (G.covers_subset h) (G.covers_subset k)

end Op

theorem Carries.restrict_op {f : F.A ⟶d G.A} (h : F.Carries G f r)
    (k : G.Covers K L) :
    (h.op K).restrict k = h.op L := by
  apply Op.ext_rf
  intros
  simp only [Op.restrict_rf_apply, Carries.op_map, Carries.map_rf, Covers.map_rf]

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric
