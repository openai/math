module
public import OAI.NumberTheory.BSD.RADCOM.C02.PP.Form

/-! # Ordered product of literal predicates -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.PP

open Layout

variable {ι : Type 1} {τ : Type} {X : Tile ι τ}
variable {A B C D S T Z Z' : Rows ι} {L M N : Layout τ}

/-! ## Bending rows -/

namespace Mat

def bendL : Mat Z (A.prod B) ≃ₗ[ℚ] Mat (Z.prod B) A where
  toFun f := ⟨fun i => Matrix.of fun a (z,b) => f i (a,b) z, by
    obtain ⟨n,h,k⟩ := f.bounded
    exact ⟨n,h,fun i a (z,b) => k i (a,b) z⟩⟩
  invFun f := ⟨fun i => Matrix.of fun (a,b) z => f i a (z,b), by
    obtain ⟨n,h,k⟩ := f.bounded
    exact ⟨n,h,fun i (a,b) z => k i a (z,b)⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

def bendR : Mat Z (A.prod B) ≃ₗ[ℚ] Mat (Z.prod A) B where
  toFun f := ⟨fun i => Matrix.of fun b (z,a) => f i (a,b) z, by
    obtain ⟨n,h,k⟩ := f.bounded
    exact ⟨n,h,fun i b (z,a) => k i (a,b) z⟩⟩
  invFun f := ⟨fun i => Matrix.of fun (a,b) z => f i b (z,a), by
    obtain ⟨n,h,k⟩ := f.bounded
    exact ⟨n,h,fun i (a,b) z => k i b (z,a)⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

lemma bendL_apply (f : Mat Z (A.prod B)) (i a zb) :
    bendL f i a zb = f i (a,zb.2) zb.1 := rfl

lemma bendL_symm_apply (f : Mat (Z.prod B) A) (i ab z) :
    bendL.symm f i ab z = f i ab.1 (z,ab.2) := rfl

lemma bendR_apply (f : Mat Z (A.prod B)) (i b za) :
    bendR f i b za = f i (za.2,b) za.1 := rfl

lemma bendR_symm_apply (f : Mat (Z.prod A) B) (i ab z) :
    bendR.symm f i ab z = f i ab.2 (z,ab.1) := rfl

lemma bendL_pre (f : Mat Z (A.prod B)) (u : Mat Z' Z) :
    bendL (f ⋄ u) = bendL f ⋄ u ⊡ id := by
  classical
  ext i a ⟨z,b⟩
  simp [bendL_apply, Matrix.mul_apply, Fintype.sum_prod_type, prod_apply, Matrix.one_apply]

lemma bendL_post (f : Mat A C) (g : Mat B D) (a : Mat Z (A.prod B)) :
    bendL (f ⊡ g ⋄ a) = f ⋄ bendL a ⋄ id ⊡ g.tr := by
  classical
  ext i c ⟨z,d⟩
  simp [bendL_apply, Matrix.mul_apply, Fintype.sum_prod_type, prod_apply,
    Matrix.one_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  ac_rfl

lemma bendR_pre (f : Mat Z (A.prod B)) (u : Mat Z' Z) :
    bendR (f ⋄ u) = bendR f ⋄ u ⊡ id := by
  classical
  ext i b ⟨z,a⟩
  simp [bendR_apply, Matrix.mul_apply, Fintype.sum_prod_type, prod_apply, Matrix.one_apply]

lemma bendR_post (f : Mat A C) (g : Mat B D) (a : Mat Z (A.prod B)) :
    bendR (f ⊡ g ⋄ a) = g ⋄ bendR a ⋄ id ⊡ f.tr := by
  classical
  ext i d ⟨z,c⟩
  simp [bendR_apply, Matrix.mul_apply, Fintype.sum_prod_type, prod_apply,
    Matrix.one_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  ac_rfl

end Mat
open Mat

/-! ## Model substitution -/

namespace Model

/-- Insert a tile on the right. -/
def insertRight (m : Model X (L ++ₗ M) Z) (y : X B M) :
    Model X L (Z.prod B) where
  eval x := (m (X.ten x y)).comap bendL.symm.toLinearMap
  map := by
    intro _ _ x x' f h c
    obtain ⟨a,rfl⟩ := bendL.surjective c
    have k : X.push (f ⊡ .id) (X.ten x y) ≤ X.ten x' y := by
      rw [X.push_ten, X.push_id]; exact X.ten_mono h le_rfl
    change a ∈ m (X.ten x y) → bendL.symm (f ⋄ bendL a) ∈ m (X.ten x' y)
    have e : bendL (f ⊡ .id ⋄ a) = f ⋄ bendL a := by simp [bendL_post]
    rw [← e, LinearEquiv.symm_apply_apply]
    exact m.map _ k

variable {m : Model X (L ++ₗ M) Z} {n : Model X (L ++ₗ M) Z'}

lemma mem_insertRight {x : X A L} {y : X B M} {a : Mat Z (A.prod B)} :
    bendL a ∈ m.insertRight y x ↔ a ∈ m (X.ten x y) := Iff.rfl

lemma Mor.insertRight {u : Mat Z' Z} (h : m.Mor n u) (y : X B M) :
    (m.insertRight y).Mor (n.insertRight y) (u ⊡ .id) := by
  intro _ x c
  obtain ⟨a,rfl⟩ := bendL.surjective c
  rw [← bendL_pre, mem_insertRight, mem_insertRight]
  exact fun ha => h _ ha

lemma insertRight_mor {y : X B M} {y' : X D M} (g : Mat B D) (h : X.push g y ≤ y') :
    (m.insertRight y).Mor (m.insertRight y') (.id ⊡ g.tr) := by
  intro _ x c
  obtain ⟨a,rfl⟩ := bendL.surjective c
  have e : bendL (.id ⊡ g ⋄ a) = bendL a ⋄ .id ⊡ g.tr := by simp [bendL_post]
  rw [← e, mem_insertRight, mem_insertRight]
  exact m.map _ (by rw [X.push_ten, X.push_id]; exact X.ten_mono le_rfl h)

/-- Insert a predicate on the left. -/
def freeze (m : Model X (L ++ₗ M) Z) (P : Form X A L) :
    Model X M (Z.prod A) where
  eval y := (P (m.insertRight y)).comap (bendR.symm.trans bendL).toLinearMap
  map := by
    intro _ _ y y' g h c
    obtain ⟨a,rfl⟩ := bendR.surjective c
    have e : bendR (.id ⊡ g ⋄ a) = g ⋄ bendR a := by simp [bendR_post]
    rw [← e]
    change bendL a ∈ P (m.insertRight y) →
      bendL (.id ⊡ g ⋄ a) ∈ P (m.insertRight y')
    rw [bendL_post, id_comp]
    exact P.nat (insertRight_mor g h)

lemma mem_freeze {P : Form X A L} {y : X B M} {a : Mat Z (A.prod B)} :
    bendR a ∈ m.freeze P y ↔ bendL a ∈ P (m.insertRight y) := Iff.rfl

lemma Mor.freeze {u : Mat Z' Z} (h : m.Mor n u) (P : Form X A L) :
    (m.freeze P).Mor (n.freeze P) (u ⊡ .id) := by
  intro _ y c
  obtain ⟨a,rfl⟩ := bendR.surjective c
  rw [← bendR_pre, mem_freeze, mem_freeze, bendL_pre]
  exact P.nat (h.insertRight y)

lemma freeze_mor {P : Form X A L} {P' : Form X C L} (f : Mat A C)
    (h : P ≤ Form.pre f P') :
    (m.freeze P).Mor (m.freeze P') (.id ⊡ f.tr) := by
  intro _ y c
  obtain ⟨a,rfl⟩ := bendR.surjective c
  have e : bendR (f ⊡ .id ⋄ a) = bendR a ⋄ .id ⊡ f.tr := by simp [bendR_post]
  rw [← e, mem_freeze, mem_freeze, bendL_post, tr_id, id_prod_id, comp_id]
  exact fun ha => h _ ha

end Model

/-! ## Product -/

namespace Form

/-- Ordered product (left equations imposed first). -/
def ten (P : Form X A L) (Q : Form X B M) : Form X (A.prod B) (L ++ₗ M) where
  eval m := (Q (m.freeze P)).comap bendR.toLinearMap
  nat := by
    intro _ _ m n u h a ha
    change bendR (a ⋄ u) ∈ Q (n.freeze P)
    rw [bendR_pre]
    exact Q.nat (h.freeze P) ha

variable {m : Model X (L ++ₗ M) Z}

lemma mem_ten {P : Form X A L} {Q : Form X B M} {a} :
    a ∈ ten P Q m ↔ bendR a ∈ Q (m.freeze P) := Iff.rfl

lemma mem_ten_atom {P : Form X A L} {y : X B M} {a} :
    a ∈ ten P (atom y) m ↔ bendL a ∈ P (m.insertRight y) := Iff.rfl

lemma atom_ten_atom (x : X A L) (y : X B M) :
    ten (atom x) (atom y) = atom (X.ten x y) :=
  ext_mem fun _ _ => Iff.rfl

lemma ten_map (f : Mat A C) (g : Mat B D) {P : Form X A L} {Q : Form X B M}
    {P' : Form X C L} {Q' : Form X D M} (h : P ≤ pre f P') (k : Q ≤ pre g Q') :
    ten P Q ≤ pre (f ⊡ g) (ten P' Q') := by
  intro _ m a
  rw [mem_pre, mem_ten, mem_ten, bendR_post]
  intro ha
  exact k _ (Q.nat (Model.freeze_mor f h) ha)

lemma ten_mono {P P' : Form X A L} {Q Q' : Form X B M} (h : P ≤ P') (k : Q ≤ Q') :
    ten P Q ≤ ten P' Q' := by
  rw [← pre_id (ten P' Q'), ← id_prod_id]
  exact ten_map _ _ (by rwa [pre_id]) (by rwa [pre_id])

lemma ten_im_iso (e : Iso A C) (g : Iso B D) (P : Form X A L) (Q : Form X B M) :
    ten (im e.hom P) (im g.hom Q) = im (e.hom ⊡ g.hom) (ten P Q) := by
  apply le_antisymm
  · rw [← Iso.prod_hom, im_iso_eq_pre (e.prod g), Iso.prod_inv]
    exact ten_map _ _ (im_iso_eq_pre e P).le (im_iso_eq_pre g Q).le
  · exact im_le.mpr (ten_map _ _ (im_le.mp le_rfl) (im_le.mp le_rfl))

lemma ten_pre (P : Form X A L) (g : Mat B D) (Q : Form X D M) :
    ten P (pre g Q) = pre (.id ⊡ g) (ten P Q) := by
  exact ext_mem fun _ _ => by
    rw [mem_ten, mem_pre, mem_pre, mem_ten, bendR_post, tr_id, id_prod_id, comp_id]

lemma pre_ten_atom (f : Mat A C) (P : Form X C L) (y : X B M) :
    ten (pre f P) (atom y) = pre (f ⊡ .id) (ten P (atom y)) := by
  exact ext_mem fun _ _ => by
    rw [mem_ten_atom, mem_pre, mem_pre, mem_ten_atom, bendL_post, tr_id, id_prod_id, comp_id]

lemma ten_im (P : Form X A L) (g : Mat B D) (Q : Form X B M) :
    ten P (im g Q) = im (.id ⊡ g) (ten P Q) := by
  apply le_antisymm
  · intro _ m a
    rw [mem_ten, mem_im, mem_im]
    rintro ⟨b,hb,h⟩
    obtain ⟨c,rfl⟩ := bendR.surjective b
    exact ⟨c,hb,bendR.injective (by simpa [bendR_post] using h)⟩
  · exact im_le.mpr (ten_map _ _ (by rw [pre_id]) (im_le.mp le_rfl))

lemma im_ten_atom (f : Mat A C) (P : Form X A L) (y : X B M) :
    ten (im f P) (atom y) = im (f ⊡ .id) (ten P (atom y)) := by
  apply le_antisymm
  · intro _ m a
    rw [mem_ten_atom, mem_im, mem_im]
    rintro ⟨b,hb,h⟩
    obtain ⟨c,rfl⟩ := bendL.surjective b
    exact ⟨c,hb,bendL.injective (by simpa [bendL_post] using h)⟩
  · exact im_le.mpr (ten_map _ _ (im_le.mp le_rfl) (by rw [pre_id]))

lemma ten_inf (P : Form X A L) (Q Q' : Form X B M) :
    ten P (Q ⊓ Q') = ten P Q ⊓ ten P Q' := rfl

lemma inf_ten_atom (P P' : Form X A L) (y : X B M) :
    ten (P ⊓ P') (atom y) = ten P (atom y) ⊓ ten P' (atom y) := rfl

lemma ten_sup (P : Form X A L) (Q Q' : Form X B M) :
    ten P (Q ⊔ Q') = ten P Q ⊔ ten P Q' := by
  refine le_antisymm ?_ (sup_le (ten_mono le_rfl le_sup_left) (ten_mono le_rfl le_sup_right))
  intro _ m a
  rw [mem_ten, sup_eval, Submodule.mem_sup, sup_eval, Submodule.mem_sup]
  rintro ⟨b,hb,c,hc,h⟩
  obtain ⟨b,rfl⟩ := bendR.surjective b
  obtain ⟨c,rfl⟩ := bendR.surjective c
  exact ⟨b,hb,c,hc,bendR.injective (by rwa [map_add])⟩

lemma sup_ten_atom (P P' : Form X A L) (y : X B M) :
    ten (P ⊔ P') (atom y) = ten P (atom y) ⊔ ten P' (atom y) := by
  refine le_antisymm ?_ (sup_le (ten_mono le_sup_left le_rfl) (ten_mono le_sup_right le_rfl))
  intro _ m a
  rw [mem_ten_atom, sup_eval, Submodule.mem_sup, sup_eval, Submodule.mem_sup]
  rintro ⟨b,hb,c,hc,h⟩
  obtain ⟨b,rfl⟩ := bendL.surjective b
  obtain ⟨c,rfl⟩ := bendL.surjective c
  exact ⟨b,hb,c,hc,bendL.injective (by rwa [map_add])⟩

lemma lift_ten (P : Form X A L) (Q : Form X B M) (t) :
    ten (lift P t) Q = lift (ten P Q) t := by
  refine ext_mem fun {Z} m a => ?_
  have h : m.freeze (lift P t) = (m.lift t).freeze P := by
    refine Model.ext fun y => SetLike.ext fun b => ?_
    obtain ⟨b,rfl⟩ := bendR.surjective b
    rw [Model.mem_freeze, Model.mem_freeze, lift_eval]
    have k : (m.insertRight y).lift t = (m.lift t).insertRight y := by
      refine Model.ext fun x => SetLike.ext fun c => ?_
      obtain ⟨c,rfl⟩ := bendL.surjective c
      change c ∈ m (X.ten (X.lift x t) y) ↔ c ∈ m (X.lift (X.ten x y) t)
      rw [X.lift_ten]
    rw [k]
  rw [lift_eval, mem_ten, mem_ten, h]

lemma ten_lift (P : Form X A L) (Q : Form X B M) (t) :
    ten P (lift Q t) = lift (ten P Q) t := by
  refine ext_mem fun {Z} m a => ?_
  have h : (m.freeze P).lift t = (m.lift t).freeze P := by
    refine Model.ext fun y => SetLike.ext fun b => ?_
    obtain ⟨b,rfl⟩ := bendR.surjective b
    change bendR b ∈ m.freeze P (X.lift y t) ↔ _
    rw [Model.mem_freeze, Model.mem_freeze]
    have k : m.insertRight (X.lift y t) = (m.lift t).insertRight y := by
      refine Model.ext fun x => SetLike.ext fun c => ?_
      obtain ⟨c,rfl⟩ := bendL.surjective c
      change c ∈ m (X.ten x (X.lift y t)) ↔ c ∈ m (X.lift (X.ten x y) t)
      rw [X.ten_lift]
    rw [k]
  rw [lift_eval, mem_ten, mem_ten, lift_eval, h]

lemma rel_ten {L' M' : Layout τ} (r : L.Hom L') (s : M.Hom M')
    (P : Form X A L) (Q : Form X B M) :
    rel (r.append s) (ten P Q) = ten (rel r P) (rel s Q) := by
  refine ext_mem fun {Z} m a => ?_
  have h : (m.along (r.append s)).freeze P = (m.freeze (rel r P)).along s := by
    refine Model.ext fun y => SetLike.ext fun b => ?_
    obtain ⟨b,rfl⟩ := bendR.surjective b
    change _ ↔ bendR b ∈ m.freeze (rel r P) (X.rel s y)
    rw [Model.mem_freeze, Model.mem_freeze, rel_eval]
    have k : (m.along (r.append s)).insertRight y =
        (m.insertRight (X.rel s y)).along r := by
      refine Model.ext fun x => SetLike.ext fun c => ?_
      obtain ⟨c,rfl⟩ := bendL.surjective c
      change c ∈ m (X.rel (r.append s) (X.ten x y)) ↔
        c ∈ m (X.ten (X.rel r x) (X.rel s y))
      rw [X.rel_ten]
    rw [k]
  rw [rel_eval, mem_ten, mem_ten, rel_eval, h]

/-! ## Coherence -/

lemma via_gate {g : A.Gate B} {r : L.Hom M} {P : Form X A L} {Q : Form X B M}
    (h : ∀ {Z} (m : Model X M Z) (a : Mat Z A),
      a ∈ P (m.along r) ↔ gate g ⋄ a ∈ Q m) :
    rel r (im (.gate g) P) = Q := by
  refine ext_mem fun m b => ?_
  rw [rel_eval, ← Iso.gate_hom, im_iso_eq_pre, mem_pre, h]
  rw [← Iso.gate_hom, Iso.hom_inv_assoc]

lemma atom_gate_iff (m : Model X M Z) (g : A.Gate B) (r : L.Hom M)
    (x : X A L) (y : X B M) (h : X.rel r (X.push (.gate g) x) = y)
    (a : Mat Z A) :
    a ∈ (m.along r) x ↔ gate g ⋄ a ∈ m y := by
  change a ∈ atom x (m.along r) ↔ gate g ⋄ a ∈ atom y m
  rw [← h, ← rel_atom, ← Iso.gate_hom, ← im_iso_atom, rel_eval, im_iso_mem]

lemma test_gate (P : Form X A L) {m : Model X L Z} {n : Model X L Z'}
    (g : Z'.Gate Z)
    (h : ∀ {B} (x : X B L) a, a ∈ m x ↔ a ⋄ gate g ∈ n x)
    {a : Mat Z A} {a' : Mat Z' A} (ha : a ⋄ gate g = a') :
    a ∈ P m ↔ a' ∈ P n := by
  subst a'
  let e := Iso.gate g
  change a ∈ P m ↔ a ⋄ e.hom ∈ P n
  constructor
  · exact P.nat (fun _ x a => (h x a).mp)
  · intro ha
    have k : n.Mor m e.inv := by
      intro _ x b hb
      apply (h x _).mpr
      change (b ⋄ e.inv) ⋄ e.hom ∈ n x
      simpa
    simpa using P.nat k ha

lemma unit (P : Form X A L) :
    rel (.right L) (im (.gate (.runit A))
      (ten P (atom (X (Rows.unit ι) .empty).o))) = P := by
  refine via_gate fun {Z} m a => ?_
  rw [mem_ten_atom]
  refine P.test_gate (Rows.Gate.runit Z).symm ?_ ?_
  · intro B x b
    obtain ⟨b,rfl⟩ := bendL.surjective b
    rw [Model.mem_insertRight, atom_gate_iff m (.runit B) _ _ _ (X.unit x)]
    have h : gate (.runit B) ⋄ b = bendL b ⋄ gate (Rows.Gate.runit Z).symm := by
      ext
      rw [gate_comp_apply, comp_gate_apply]
      rfl
    rw [h]
  · ext
    rw [comp_gate_apply, gate_comp_apply]
    rfl

lemma swap_atom (P : Form X A L) (y : X B M) :
    rel (.swap L M) (im (.gate (.swap A B))
      (ten P (atom y))) = ten (atom y) P := by
  refine via_gate fun {Z} m a => ?_
  rw [mem_ten_atom, mem_ten]
  have h : (m.along (.swap L M)).insertRight y = m.freeze (atom y) := by
    refine Model.ext fun {C} x => SetLike.ext fun b => ?_
    obtain ⟨b,rfl⟩ := bendL.surjective b
    rw [Model.mem_insertRight, atom_gate_iff m _ _ _ _ (X.swap x y)]
    have e : bendL b = bendR (gate (.swap C B) ⋄ b) := by
      ext
      rw [bendR_apply, gate_comp_apply]; rfl
    rw [e]; rfl
  have e : bendL a = bendR (gate (.swap A B) ⋄ a) := by
    ext
    rw [bendR_apply, gate_comp_apply]; rfl
  rw [h, e]

lemma freeze_mem {P : Form X A L} {y : X B M} {b} :
    b ∈ m.freeze P y ↔ bendL (bendR.symm b) ∈ P (m.insertRight y) := Iff.rfl

lemma insert_mem {y : X B M} {x : X A L} {b} :
    b ∈ m.insertRight y x ↔ bendL.symm b ∈ m (X.ten x y) := Iff.rfl

lemma ten_assoc (P : Form X A L) (Q : Form X B M) (R : Form X C N) :
    rel (.assoc L M N) (im (.gate (.assoc A B C))
      (ten (ten P Q) R)) = ten P (ten Q R) := by
  refine via_gate fun {Z} m a => ?_
  rw [mem_ten, mem_ten, mem_ten]
  refine R.test_gate (.assoc Z A B) ?_ (by
    ext
    rw [comp_gate_apply, bendR_apply, bendR_apply, bendR_apply, gate_comp_apply]
    rfl)
  intro D z b
  rw [freeze_mem, freeze_mem, mem_ten]
  let g : ((Z.prod A).prod D).Gate ((Z.prod D).prod A) :=
    ((Rows.Gate.assoc Z A D).trans (.prod (.refl _) (.swap A D))).trans
      (Rows.Gate.assoc Z D A).symm
  refine Q.test_gate g ?_ (by
    ext
    simp only [comp_gate_apply, bendL_apply, bendR_apply, bendR_symm_apply]; rfl)
  intro E y c
  rw [freeze_mem, insert_mem, freeze_mem]
  let k : (Z.prod (E.prod D)).Gate ((Z.prod D).prod E) :=
    ((Rows.Gate.refl Z).prod (.swap E D)).trans (Rows.Gate.assoc Z D E).symm
  refine P.test_gate k ?_ (by
    ext
    simp only [comp_gate_apply, bendL_apply, bendL_symm_apply, bendR_symm_apply]; rfl)
  intro F x d
  rw [insert_mem, insert_mem, insert_mem, atom_gate_iff m _ _ _ _ (X.assoc x y z)]
  have h : gate (.assoc F E D) ⋄ bendL.symm (bendL.symm d) =
      bendL.symm (d ⋄ gate k) := by
    ext
    simp only [gate_comp_apply, bendL_symm_apply, comp_gate_apply]; rfl
  rw [h]

end Form
end OAI.NumberTheory.BSD.RADCOM.PP
