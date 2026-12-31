module

public import OAI.NumberTheory.Langlands.BlochKato.TP.REC.Rig.Radius
public import OAI.NumberTheory.Langlands.BlochKato.TP.REC.Pdot

/-!
# Splitting raw equalizers by splitting tests
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.REC

open Scale Studio CX CX.Stream

section

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  {I : Batch} {R : Type} [Ring R] {J : Type}
  {F : Fabric R (HD I K)}
  {S : Finset (Place ℚ)} {d : Shift (HD I K)}

variable {a b c : Poles K}

lemma ascend (ac : a ≤ c) (x) :
    Climb (nest S (offset I a) x) (nest S (offset I c) x) :=
  ⟨fun _ => offset_mono ac _, by simp [nest, add_assoc]⟩

def higher {x} {k : Set (HD I K)} (ac : a ≤ c) :
    Port F J k (nest S (offset I a) x) →ₗ[R] Port F J k (nest S (offset I c) x) :=
  grow (ascend ac x)

lemma inc_higher {x} (k) (ac : a ≤ c) (u : Leaf S F J (offset I a) x) :
    inc F k (higher ac u) = higher ac (inc F k u) :=
  inc_grow ..

abbrev Stack (S : Finset (Place ℚ)) (F : Fabric R (HD I K)) (J : Type)
    (ac : a ≤ c) (bc : b ≤ c) (x) (k : Set (HD I K)) :=
  (higher (S:=S) (F:=F) (J:=J) (x:=x) (k:=k) ac).coprod (higher bc)

def taller (x δ) (ac : a ≤ c) :
    (J → (F.slot ∅ (glimpse S (offset I a) x δ)).H 1) →ₗ[R]
      (J → (F.slot ∅ (glimpse S (offset I c) x δ)).H 1) :=
  LinearMap.pi fun j => (F.up ∅ (offset_mono ac _)).H 1 ∘ₗ LinearMap.proj j

variable [Fintype J] {M : Roll F J} {spin : F.Spin} {η : ℝ} {A : Set ℕ}

def Volume.ofLeaves (u : ∀ x, Leaf S F J d x)
    (g : ∀ x ∈ A, GoodLeaf spin (u x))
    (h : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → Related η M (u x) (u y)) :
    Volume S η A M spin d :=
  ⟨mask A (fun x => (u x).val), mask_fair (fun x _ => (u x).property) g
    (fun x y e hx hy xy => h x hx y hy xy e)⟩

lemma eq_add_of_inj {X Y Z : Type} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    [Module R X] [Module R Y] [Module R Z]
    {f : X →ₗ[R] Z} {g : Y →ₗ[R] Z} (inj : Function.Injective (f.coprod g))
    {x x' y y'} (h : f x + g y = f x' + g y') : x = x' ∧ y = y' :=
  Prod.mk.inj (inj (a₁:=(x,y)) (a₂:=(x',y')) h)

variable {x y : ℕ} {e : Seam K}

lemma send_higher
    {v : Leaf S F J (offset I a) y} {w : Pad S F J (offset I a) x y e}
    (h : Step pureFees (bus S M x y e) (inc F _ v) w) (ac : a ≤ c) :
    Step pureFees (bus S M x y e) (inc F _ (higher ac v)) (higher ac w) := by
  rw [inc_higher]
  exact Step.grow _ _ (by simp [nest, add_assoc]) h

lemma match_higher
    {u : Leaf S F J (offset I a) x} {v : Leaf S F J (offset I a) y}
    (h : Match S M e u v) (ac : a ≤ c) :
    Match S M e (higher ac u) (higher ac v) := by
  unfold Match
  rw [inc_higher _ _ u]
  exact send_higher h ac

end

namespace Rig

open Scale Studio CX CX.Stream

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  {I : Batch} {R : Type} [Ring R] {J : Type}
  {F : Fabric R (HD I K)}
  {S : Finset (Place ℚ)} {d : Shift (HD I K)}

variable [Fintype J] [DecidableEq J] [PaletteAPI K]
  {p : Panel K} {M : Roll F J} {spin : F.Spin} (r : Rig p S M spin)
  {x y : ℕ} {e : Seam K} {a b c : Poles K} (ac : a ≤ c) (bc : b ≤ c)
  {A : Set ℕ} {η : ℝ} (hη : 0 < η)

include r

lemma split_match (xy : x ≠ y) (he : Postcard e)
    (inj : Function.Injective (Stack S F J ac bc x (edge x y e)))
    {u : Leaf S F J (offset I a) x} {v : Leaf S F J (offset I a) y}
    {u' : Leaf S F J (offset I b) x} {v' : Leaf S F J (offset I b) y}
    (h : Match S M e (higher ac u + higher bc u') (higher ac v + higher bc v')) :
    Match S M e u v ∧ Match S M e u' v' := by
  obtain ⟨w,s⟩ := r.send xy he v
  obtain ⟨w',s'⟩ := r.send xy he v'
  have t : Sent M (higher ac v + higher bc v') (higher ac w + higher bc w') := by
    unfold Sent
    rw [map_add]
    exact Step.add (nest_anti ..) (r.sits xy he).strong (send_higher s _) (send_higher s' _)
  have eq := r.unique xy he t h
  rw [map_add, inc_higher, inc_higher] at eq
  obtain ⟨rfl,rfl⟩ := eq_add_of_inj inj eq
  exact ⟨s,s'⟩

include hη

lemma rel_higher (xy : x ≠ y) {u : Leaf S F J (offset I a) x}
    {v : Leaf S F J (offset I a) y} (h : Related η M u v) :
    Related η M (higher ac u) (higher ac v) :=
  (r.related_iff xy hη).mpr fun e he => match_higher ((r.related_iff xy hη).mp h e he) ac

local notation "V " q:arg => Volume S η A M spin (offset I q)

def enlarge : V a →ₗ[R] V c where
  toFun u := ⟨fun x => (higher ac (u.leaf x)).val,
    show Fair .. from {
      outside := fun x h => by
        have : u.leaf x = 0 := Subtype.ext (u.fair.outside x h)
        rw [this, map_zero]
        rfl
      keeps := fun x => (higher ac (u.leaf x)).property
      dot := fun x => Plain.grow (show Plain spin (u.leaf x) from u.fair.dot x)
        (ascend ac _)
      ride := fun x y e hx hy xy => r.rel_higher ac hη xy (u.rel x hx y hy xy) e
    }⟩
  map_add' u v := Subtype.ext (funext fun x =>
    congrArg Subtype.val (map_add (higher ac) (u.leaf x) (v.leaf x)))
  map_smul' t u := Subtype.ext (funext fun x =>
    congrArg Subtype.val (map_smul (higher ac) t (u.leaf x)))

lemma view_enlarge (u : V a) (x δ) :
    taller x δ ac (view x δ u) = view x δ (r.enlarge ac hη u) := by
  funext j
  let p := seen S (offset I a) x δ
  let q := seen S (offset I c) x δ
  exact (up_comp p (offset_mono ac _) _).trans (up_comp (offset_mono ac _) q _).symm

lemma split_volume (m : ℕ → ℝ)
    (leaf : ∀ x ∈ A, Function.Bijective (Stack S F J ac bc x ∅))
    (edge : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ∀ e, Heavy (m y) e →
      Function.Injective (Stack S F J ac bc x (edge x y e))) :
    Function.Bijective
      ((r.enlarge ac hη).coprod (r.enlarge bc hη) : V a × V b →ₗ[R] V c) := by
  constructor
  · rintro ⟨u,v⟩ ⟨u',v'⟩ h
    have eq (x) (hx : x ∈ A) : u.leaf x = u'.leaf x ∧ v.leaf x = v'.leaf x :=
      eq_add_of_inj (leaf x hx).1 (congrArg (fun w : V c => w.leaf x) h)
    exact Prod.ext (Volume.ext fun x hx => congrArg Subtype.val (eq x hx).1)
      (Volume.ext fun x hx => congrArg Subtype.val (eq x hx).2)
  · intro w
    have get (x) : ∃ u v, x ∈ A → higher ac u + higher bc v = w.leaf x := by
      by_cases hx : x ∈ A
      · obtain ⟨⟨u,v⟩,h⟩ := (leaf x hx).2 (w.leaf x)
        exact ⟨u,v,fun _ => h⟩
      · exact ⟨0,0,fun h => (hx h).elim⟩
    choose u v eq using get
    have dots (x) (hx : x ∈ A) : GoodLeaf spin (u x) ∧ GoodLeaf spin (v x) :=
      plain_split (leaf x hx).1 (show Plain spin (higher ac (u x) + higher bc (v x)) by
        rw [eq x hx]; exact w.fair.dot x)
    have rel (x) (hx : x ∈ A) (y) (hy : y ∈ A) (xy : x ≠ y) :
        Related η M (u x) (u y) ∧ Related η M (v x) (v y) := by
      rw [r.related_iff_heavy xy hη (m y), r.related_iff_heavy xy hη (m y),
        ← forall_and]
      intro e
      rw [← forall_and]
      intro he
      apply r.split_match ac bc xy he.card (edge x hx y hy xy e he)
      rw [eq x hx, eq y hy]
      exact (r.related_iff xy hη).mp (w.rel x hx y hy xy) e he.card
    let u' : V a := Volume.ofLeaves u (fun x hx => (dots x hx).1)
      (fun x hx y hy xy => (rel x hx y hy xy).1)
    let v' : V b := Volume.ofLeaves v (fun x hx => (dots x hx).2)
      (fun x hx y hy xy => (rel x hx y hy xy).2)
    refine ⟨(u',v'),Volume.ext (fun x hx => ?_)⟩
    have hu : u'.leaf x = u x := Subtype.ext (mask_in (fun x => (u x).val) hx)
    have hv : v'.leaf x = v x := Subtype.ext (mask_in (fun x => (v x).val) hx)
    have hx' := eq x hx
    rw [← hu, ← hv] at hx'
    exact congrArg Subtype.val hx'

end Rig

end OAI.NumberTheory.Langlands.BlochKato.TP.REC
