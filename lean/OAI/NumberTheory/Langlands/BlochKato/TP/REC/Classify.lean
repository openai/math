module

public import OAI.NumberTheory.Langlands.BlochKato.TP.REC.Port
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Cover
import OAI.NumberTheory.Langlands.BlochKato.TP.DC.MVProd

/-!
# Splitting ports using rectangular CRT
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.REC

open Studio DC Filter Function

variable {R D : Type} [Ring R]

/-- CRT splitting at one degree. -/
private lemma split_MV {A B C E : DC R} {p : A ⟶d B} {q : A ⟶d C}
    {s : B ⟶d E} {t : C ⟶d E} (h : MV p q s t)
    {i} (hi : A.Van i) (hj : A.Van (i+1)) :
    Bijective (LinearMap.coprod (s.H i) (t.H i)) := by
  have aux : Bijective ((s.coprod (-t)).H i) :=
    ⟨inj_of_van (h.prod_short.exact_H i) hi,
     surj_of_van (h.prod_short.exact_H_δ i _ rfl) hj⟩
  have perm : Bijective (fun x : B.H i × C.H i => (x.1, -x.2)) :=
    Involutive.bijective (fun x => by simp)
  have eq :
      ⇑(LinearMap.coprod (s.H i) (t.H i)) =
      ((s.coprod (-t)).H i ∘ (prodH B C i).symm) ∘ (fun x => (x.1, -x.2)) := by
    funext x
    simp [Hom.coprod_H]
    rw [eq_neg_iff_add_eq_zero, ← LinearMap.add_apply, ← Hom.add_H,
      add_neg_cancel, Hom.zero_H, LinearMap.zero_apply]
  rw [eq]
  exact (aux.comp (prodH B C i).symm.bijective).comp perm

variable [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
  {F : Fabric R D} {J : Type} {K : Set D} {d e z : ℕ → D}

structure Climb (d e : ℕ → D) : Prop where
  le : d ≤ e
  iff : ∀ {n m}, d n ≤ d m ↔ e n ≤ e m

lemma climb {a : D} (ha : 0 ≤ a) (h : ∀ n, e n = d n + a) : Climb d e where
  le n := by rw [h]; exact le_add_of_nonneg_right ha
  iff := by intros; simp [h]

def grow (p : Climb d e) : Port F J K d →ₗ[R] Port F J K e where
  toFun x := ⟨fun n j => (F.up K (p.le n)).H 1 (x.val n j), by
    intro n m h j
    dsimp
    rw [up_comp, ← x.property (p.iff.mpr h) j, up_comp]⟩
  map_add' x y := Subtype.ext (funext fun n => funext fun j =>
    map_add ((F.up K (p.le n)).H 1) (x.val n j) (y.val n j))
  map_smul' r x := Subtype.ext (funext fun n => funext fun j =>
    map_smul ((F.up K (p.le n)).H 1) r (x.val n j))

lemma grow_val (p : Climb d e) (x : Port F J K d) (n j) :
    (grow p x).val n j = (F.up K (p.le n)).H 1 (x.val n j) := rfl

private lemma pair_port (anti : Antitone z) (p : Climb d z) (q : Climb e z)
    (P : ∀ n, (J → (F.slot K (d n)).H 1) → (J → (F.slot K (e n)).H 1) → Prop)
    (uq : ∀ᶠ n in atTop, ∃! xy : _ × _, P n xy.1 xy.2)
    (down : ∀ n m (h : z n ≤ z m) x y, P n x y →
      P m (fun j => (F.up K (p.iff.mpr h)).H 1 (x j))
          (fun j => (F.up K (q.iff.mpr h)).H 1 (y j))) :
    ∃ x : Port F J K d, ∃ y : Port F J K e, ∀ n, P n (x.val n) (y.val n) := by
  have px (n m) h x (hx : ∃ y, P n x y) :
      ∃ y', P m (fun j => (F.up K h).H 1 (x j)) y' := by
    obtain ⟨y,hy⟩ := hx
    exact ⟨_,down n m (p.iff.mp h) _ _ hy⟩
  have ux : ∀ᶠ n in atTop, ∃! x, ∃ y, P n x y := by
    filter_upwards [uq] with n hn
    obtain ⟨⟨x,y⟩,hh,only⟩ := hn
    exact ⟨x,⟨y,hh⟩,fun x' ⟨y',hh'⟩ => congrArg Prod.fst (only (x',y') hh')⟩
  obtain ⟨x,hx⟩ := mk_port (fun _ _ h => p.iff.mpr (anti h)) _ ux px
  refine ⟨x, mk_port (fun _ _ h => q.iff.mpr (anti h)) _ ?_ ?_⟩
  · filter_upwards [uq] with n hn
    obtain ⟨y,hy⟩ := hx n
    exact ⟨y,hy,fun y' hy' => congrArg Prod.snd
      (hn.unique (y₁ := (x.val n,y')) (y₂ := (x.val n,y)) hy' hy)⟩
  · intro n m h y hy
    rw [← funext (x.property (p.iff.mpr (q.iff.mp h)))]
    exact down n m (q.iff.mp h) _ _ hy

private lemma split_grow (anti : Antitone z) (p : Climb d z) (q : Climb e z)
    (h : ∀ᶠ n in atTop, Bijective <| LinearMap.coprod ((F.up K (p.le n)).H 1)
      ((F.up K (q.le n)).H 1)) :
    Bijective <| LinearMap.coprod (grow (F := F) (J := J) (K := K) p) (grow q) := by
  constructor
  · rintro ⟨x,y⟩ ⟨x',y'⟩ he
    change grow p x + grow q y = grow p x' + grow q y' at he
    have hu : ∀ᶠ n in atTop, ∀ j, (x.val n j, y.val n j) = (x'.val n j, y'.val n j) := by
      filter_upwards [h] with n hn j
      exact hn.1 (congrArg (fun u => u.val n j) he)
    refine Prod.ext
      (Port.eq_tail (fun _ _ h' => p.iff.mpr (anti h')) ?_)
      (Port.eq_tail (fun _ _ h' => q.iff.mpr (anti h')) ?_)
    · exact hu.mono (fun _ e j => congrArg Prod.fst (e j))
    · exact hu.mono (fun _ e j => congrArg Prod.snd (e j))
  intro u
  let P := fun n (x : J → _) (y : J → _) => ∀ j,
    (F.up K (p.le n)).H 1 (x j) + (F.up K (q.le n)).H 1 (y j) = u.val n j
  suffices ∃ x : Port F J K d, ∃ y : Port F J K e, ∀ n, P n (x.val n) (y.val n) by
    obtain ⟨x,y,hh⟩ := this
    exact ⟨(x,y), Subtype.ext (funext fun n => funext (hh n))⟩
  refine pair_port anti p q P ?_ ?_
  · filter_upwards [h] with n hn
    choose xy eq using fun j => hn.2 (u.val n j)
    refine ⟨(fun j => (xy j).1, fun j => (xy j).2), eq, fun ⟨x,y⟩ hh => ?_⟩
    have same (j) : (x j,y j) = xy j := hn.1 ((hh j).trans (eq j).symm)
    exact Prod.ext (funext fun j => congrArg Prod.fst (same j))
      (funext fun j => congrArg Prod.snd (same j))
  · intro n m k x y he j
    rw [← u.property k j, ← he j, map_add]
    simp only [up_comp]

/-- CRT splitting at one depth. Also for observation ports at finite depths. -/
lemma split_slot {a b x y t : D} (crt : F.CRT a b) (hK : K.Finite) (reg : F.Reg K)
    (hx : x ≤ t) (hy : y ≤ t) (xa : t = x + a) (yb : t = y + b)
    (h1 : (F.slot K (x-b)).Van 1) (h2 : (F.slot K (x-b)).Van 2) :
    Bijective (LinearMap.coprod ((F.up K hx).H 1) ((F.up K hy).H 1)) := by
  have e : y = x-b+a := by rw [sub_add_eq_add_sub, ← xa, yb, add_sub_cancel_right]
  have k : x-b ≤ y := e.symm ▸ le_add_of_nonneg_right crt.left
  exact split_MV (crt.symm.mv hK reg (sub_le_self x crt.right) k hx hy
    (sub_add_cancel _ _).symm e xa) h1 h2

/-- CRT splitting on ports. -/
lemma split_port {a b : D} (crt : F.CRT a b) (hK : K.Finite) (reg : F.Reg K)
    (anti : Antitone z) (p : Climb d z) (q : Climb e z)
    (da : ∀ n, z n = d n + a) (eb : ∀ n, z n = e n + b)
    (h1 : ∀ᶠ n in atTop, (F.slot K (d n-b)).Van 1)
    (h2 : ∀ᶠ n in atTop, (F.slot K (d n-b)).Van 2) :
    Bijective <| LinearMap.coprod (grow (F := F) (J := J) (K := K) p) (grow q) := by
  apply split_grow anti
  filter_upwards [h1,h2] with n hn hn'
  exact split_slot crt hK reg _ _ (da n) (eb n) hn hn'

end OAI.NumberTheory.Langlands.BlochKato.TP.REC
