module
public import OAI.NumberTheory.BSD.RADCOM.C02.PP.TileBasic

/-! # Literal linear predicates -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.PP

open Layout

variable {ι : Type 1} {τ : Type} {X : Tile ι τ}
variable {A B C D S T Z Z' : Rows ι} {L M N : Layout τ}

/-- An interpretation of tile predicates by subspaces out of the test rows. -/
structure Model (X : Tile ι τ) (L : Layout τ) (Z : Rows ι) where
  eval {_A} : X _A L → Submodule ℚ (Mat Z _A)
  map {_A _B} {x : X _A L} {y : X _B L} (f : Mat _A _B) (h : X.push f x ≤ y)
    {a} (ha : a ∈ eval x) : f ⋄ a ∈ eval y

namespace Model

instance : CoeFun (Model X L Z) (fun _ => ∀ {R}, X R L → Submodule ℚ (Mat Z R)) :=
  ⟨fun m => @m.eval⟩

@[ext] lemma ext {m n : Model X L Z} (h : ∀ {A} (x : X A L), m x = n x) : m = n := by
  cases m; cases n
  congr
  funext A x
  exact h x

lemma mono (m : Model X L Z) {x y : X A L} (h : x ≤ y) : m x ≤ m y := by
  intro a ha
  simpa using m.map .id ((X.push_id x).trans_le h) ha

def Mor (m : Model X L Z) (n : Model X L Z') (u : Mat Z' Z) : Prop :=
  ∀ ⦃A⦄ (x : X A L) ⦃a⦄, a ∈ m x → a ⋄ u ∈ n x

end Model

/-- Literal predicate, natural for model morphisms. -/
structure Form (X : Tile ι τ) (A : Rows ι) (L : Layout τ) where
  eval {R} : Model X L R → Submodule ℚ (Mat R A)
  nat {R R'} {m : Model X L R} {n : Model X L R'} {u} (h : m.Mor n u)
    {a} (ha : a ∈ eval m) : a ⋄ u ∈ eval n

namespace Form

instance : CoeFun (Form X A L) (fun _ => ∀ {R}, Model X L R → Submodule ℚ (Mat R A)) :=
  ⟨fun P => @P.eval⟩

@[ext] lemma ext {P Q : Form X A L} (h : ∀ {Z} (m : Model X L Z), P m = Q m) : P = Q := by
  cases P; cases Q
  congr
  funext Z m
  exact h m

instance : PartialOrder (Form X A L) where
  le P Q := ∀ ⦃Z⦄ (m : Model X L Z), P m ≤ Q m
  le_refl _ _ _ := le_rfl
  le_trans _ _ _ h k _ m := le_trans (h m) (k m)
  le_antisymm _ _ h k := ext fun m => le_antisymm (h m) (k m)

lemma ext_mem {P Q : Form X A L}
    (h : ∀ {Z} (m : Model X L Z) a, a ∈ P m ↔ a ∈ Q m) : P = Q :=
  ext fun m => SetLike.ext (h m)

instance : Lattice (Form X A L) where
  inf P Q :=
    { eval := fun m => P m ⊓ Q m
      nat := fun h _ ha => ⟨P.nat h ha.1, Q.nat h ha.2⟩ }
  inf_le_left _ _ _ _ := inf_le_left
  inf_le_right _ _ _ _ := inf_le_right
  le_inf _ _ _ h k _ m := le_inf (h m) (k m)
  sup P Q :=
    { eval := fun m => P m ⊔ Q m
      nat := by
        intro _ _ _ _ _ h _ ha₀
        obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp ha₀
        rw [Mat.add_comp]
        exact Submodule.add_mem_sup (P.nat h ha) (Q.nat h hb) }
  le_sup_left _ _ _ _ := le_sup_left
  le_sup_right _ _ _ _ := le_sup_right
  sup_le _ _ _ h k _ m := sup_le (h m) (k m)

lemma sup_eval (P Q : Form X A L) (m : Model X L Z) : (P ⊔ Q) m = P m ⊔ Q m := rfl

lemma inf_eval (P Q : Form X A L) (m : Model X L Z) : (P ⊓ Q) m = P m ⊓ Q m := rfl

def atom (x : X A L) : Form X A L where
  eval m := m x
  nat h _ ha := h x ha

lemma atom_eval (x : X A L) (m : Model X L Z) : atom x m = m x := rfl

lemma atom_mono {x y : X A L} (h : x ≤ y) : atom x ≤ atom y := fun _ m => m.mono h

/-! ## Images and preimages -/

def im (f : Mat A B) (P : Form X A L) : Form X B L where
  eval m := (P m).map f.post
  nat := by
    rintro _ _ _ _ _ h _ ⟨a,ha,rfl⟩
    exact ⟨_, P.nat h ha, (Mat.assoc ..).symm⟩

def pre (f : Mat A B) (P : Form X B L) : Form X A L where
  eval m := (P m).comap f.post
  nat := by
    intro _ _ m n u h a ha
    change f ⋄ a ⋄ u ∈ P n
    rw [← Mat.assoc]
    exact P.nat h ha

lemma mem_im {f : Mat A B} {P : Form X A L} {m : Model X L Z} {b} :
    b ∈ im f P m ↔ ∃ a ∈ P m, f ⋄ a = b := Iff.rfl

lemma im_mem (f : Mat A B) {P : Form X A L} {m : Model X L Z} {a} (ha : a ∈ P m) :
    f ⋄ a ∈ im f P m := ⟨a,ha,rfl⟩

lemma mem_pre {f : Mat A B} {P : Form X B L} {m : Model X L Z} {a} :
    a ∈ pre f P m ↔ f ⋄ a ∈ P m := Iff.rfl

lemma im_le {f : Mat A B} {P : Form X A L} {Q : Form X B L} :
    im f P ≤ Q ↔ P ≤ pre f Q := by
  constructor
  · exact fun h _ m _ ha => h m (im_mem f ha)
  · intro h _ m _ hb
    obtain ⟨a,ha,rfl⟩ := mem_im.mp hb
    exact h m ha

lemma gc (f : Mat A B) : GaloisConnection (im (X := X) (L := L) f) (pre f) :=
  fun _ _ => im_le

lemma im_mono (f : Mat A B) {P Q : Form X A L} (h : P ≤ Q) :
    im f P ≤ im f Q := (gc f).monotone_l h

lemma pre_mono (f : Mat A B) {P Q : Form X B L} (h : P ≤ Q) :
    pre f P ≤ pre f Q := (gc f).monotone_u h

@[simp] lemma pre_id (P : Form X A L) : pre .id P = P :=
  ext_mem fun _ _ => by rw [mem_pre, Mat.id_comp]

@[simp] lemma im_id (P : Form X A L) : im .id P = P :=
  ext_mem fun _ _ => by simp [mem_im]

lemma pre_comp (f : Mat B C) (g : Mat A B) (P : Form X C L) :
    pre (f ⋄ g) P = pre g (pre f P) :=
  ext_mem fun _ _ => by simp only [mem_pre, Mat.assoc]

lemma im_comp (f : Mat B C) (g : Mat A B) (P : Form X A L) :
    im (f ⋄ g) P = im f (im g P) := by
  refine eq_of_forall_ge_iff fun _ => ?_
  rw [im_le, im_le, im_le, pre_comp]

lemma im_pre_le_pre_im {i : Mat A B} {j : Mat C D} {p : Mat A C} {q : Mat B D}
    (h : j ⋄ p = q ⋄ i) (P : Form X B L) :
    im p (pre i P) ≤ pre j (im q P) := by
  rw [← im_le, ← im_comp, h, im_comp]
  exact im_mono q (im_le.mpr le_rfl)

lemma im_sup (f : Mat A B) (P Q : Form X A L) :
    im f (P ⊔ Q) = im f P ⊔ im f Q :=
  (gc f).l_sup

lemma im_iso_eq_pre (e : Iso A B) (P : Form X A L) :
    im e.hom P = pre e.inv P := by
  refine ext_mem fun m b => ?_
  rw [mem_im, mem_pre]
  constructor
  · rintro ⟨a,ha,rfl⟩
    rwa [Iso.inv_hom_assoc]
  · exact fun h => ⟨_,h,e.hom_inv_assoc b⟩

lemma im_iso_mem (e : Iso A B) {P : Form X A L} {m : Model X L Z} {a} :
    e.hom ⋄ a ∈ im e.hom P m ↔ a ∈ P m := by
  rw [im_iso_eq_pre, mem_pre, Iso.inv_hom_assoc]

lemma im_iso_inf (e : Iso A B) (P Q : Form X A L) :
    im e.hom (P ⊓ Q) = im e.hom P ⊓ im e.hom Q := by
  simp only [im_iso_eq_pre]; rfl

lemma im_atom_le {f : Mat A B} {x : X A L} {y : X B L} (h : X.push f x ≤ y) :
    im f (atom x) ≤ atom y :=
  im_le.mpr (fun _ m _ ha => m.map f h ha)

lemma im_iso_atom (e : Iso A B) (x : X A L) :
    im e.hom (atom x) = atom (X.push e.hom x) := by
  refine le_antisymm (im_atom_le le_rfl) ?_
  rw [im_iso_eq_pre, ← im_le]
  exact im_atom_le (by rw [← X.push_comp, e.inv_hom, X.push_id])

/-! ## Direct sum -/

def sum (P : Form X A L) (Q : Form X B L) : Form X (A.sum B) L :=
  pre .fst P ⊓ pre .snd Q

lemma mem_sum {P : Form X A L} {Q : Form X B L} {m : Model X L Z} {a} :
    a ∈ sum P Q m ↔ Mat.fst ⋄ a ∈ P m ∧ Mat.snd ⋄ a ∈ Q m := Iff.rfl

lemma pair_mem_sum {P : Form X A L} {Q : Form X B L} {m : Model X L Z}
    {a : Mat Z A} {b : Mat Z B} :
    a.pair b ∈ sum P Q m ↔ a ∈ P m ∧ b ∈ Q m := by
  rw [mem_sum, Mat.fst_pair, Mat.snd_pair]

lemma inl_mem_sum {P : Form X A L} {Q : Form X B L} {m : Model X L Z} {a} :
    Mat.inl ⋄ a ∈ sum P Q m ↔ a ∈ P m := by simp [mem_sum]

lemma inr_mem_sum {P : Form X A L} {Q : Form X B L} {m : Model X L Z} {b} :
    Mat.inr ⋄ b ∈ sum P Q m ↔ b ∈ Q m := by simp [mem_sum]

lemma sum_eq_sup (P : Form X A L) (Q : Form X B L) :
    sum P Q = im .inl P ⊔ im .inr Q := by
  apply le_antisymm
  · intro _ m a ha
    rw [sup_eval, ← Mat.pair_proj a, Mat.pair]
    exact Submodule.add_mem_sup (im_mem _ ha.1) (im_mem _ ha.2)
  · exact sup_le (im_le.mpr (fun _ _ _ ha => inl_mem_sum.mpr ha))
      (im_le.mpr (fun _ _ _ ha => inr_mem_sum.mpr ha))

lemma sum_atom (x : X A L) (y : X B L) :
    sum (atom x) (atom y) = atom (X.sum x y) := by
  apply le_antisymm
  · rw [sum_eq_sup]
    exact sup_le (im_atom_le (X.inl_le x y)) (im_atom_le (X.inr_le x y))
  · exact le_inf (im_le.mp (im_atom_le (X.fst_sum x y).le))
      (im_le.mp (im_atom_le (X.snd_sum x y).le))

lemma im_add (P Q : Form X A L) :
    im (Mat.fst + Mat.snd) (sum P Q) = P ⊔ Q := by
  rw [sum_eq_sup, im_sup, ← im_comp, ← im_comp]
  simp

lemma pre_diff (P Q : Form X A L) :
    pre (-Mat.inl + Mat.inr) (sum P Q) = P ⊓ Q := by
  exact ext_mem fun _ _ => by simp [mem_pre, mem_sum, inf_eval]

lemma im_fst_sum (P : Form X A L) (Q : Form X B L) :
    im .fst (sum P Q) = P := by
  refine le_antisymm (im_le.mpr inf_le_left) (fun _ m a ha => ?_)
  exact mem_im.mpr ⟨_, inl_mem_sum.mpr ha, Mat.fst_inl_assoc _⟩

lemma pre_inr_sum (P : Form X A L) (Q : Form X B L) :
    pre .inr (sum P Q) = Q :=
  ext_mem fun _ _ => inr_mem_sum

lemma sum_inf (P P' : Form X A L) (Q Q' : Form X B L) :
    sum (P ⊓ P') (Q ⊓ Q') = sum P Q ⊓ sum P' Q' :=
  ext_mem fun _ _ => and_and_and_comm

lemma sum_sup (P P' : Form X A L) (Q Q' : Form X B L) :
    sum (P ⊔ P') (Q ⊔ Q') = sum P Q ⊔ sum P' Q' := by
  simp only [sum_eq_sup, im_sup]; exact sup_sup_sup_comm ..

lemma im_diag_sum (f : Mat A C) (g : Mat B D) (P : Form X A L) (Q : Form X B L) :
    im (f.diag g) (sum P Q) = sum (im f P) (im g Q) := by
  simp only [sum_eq_sup, im_sup, ← im_comp, Mat.diag_inl, Mat.diag_inr]

end Form

/-! ## Shifts and layout actions -/

namespace Model

def lift (m : Model X L Z) (t : ℝ) : Model X L Z where
  eval x := m (X.lift x t)
  map f h _ ha := m.map f (by rw [X.push_lift]; exact Moment.Plate.mono_lift _ t h) ha

def along (r : L.Hom M) (m : Model X M Z) : Model X L Z where
  eval x := m (X.rel r x)
  map f h _ ha := m.map f (by rw [← X.rel_push]; exact X.rel_mono r h) ha

lemma lift_zero (m : Model X L Z) : m.lift 0 = m :=
  ext fun x => congrArg (fun z => m z) (Moment.Plate.lift_zero _ x)

lemma lift_lift (m : Model X L Z) (s t : ℝ) : (m.lift t).lift s = m.lift (s+t) :=
  ext fun x => congrArg (fun z => m z) (Moment.Plate.lift_lift _ x s t)

lemma along_id (m : Model X L Z) : m.along (.refl L) = m :=
  ext fun x => congrArg (fun z => m z) (X.rel_id x)

lemma along_trans (r : L.Hom M) (s : M.Hom N) (m : Model X N Z) :
    m.along (r.trans s) = (m.along s).along r :=
  ext fun x => congrArg (fun z => m z) (X.rel_trans r s x)

lemma lift_along (r : L.Hom M) (m : Model X M Z) (t) :
    (m.along r).lift t = (m.lift t).along r :=
  ext fun x => congrArg (fun z => m z) (X.rel_lift r x t)

end Model

namespace Form

def lift (P : Form X A L) (t : ℝ) : Form X A L where
  eval m := P (m.lift t)
  nat h _ ha := P.nat (fun _ x => h (X.lift x t)) ha

def rel (r : L.Hom M) (P : Form X A L) : Form X A M where
  eval m := P (m.along r)
  nat h _ ha := P.nat (fun _ x => h (X.rel r x)) ha

lemma lift_eval (P : Form X A L) (t) (m : Model X L Z) :
    lift P t m = P (m.lift t) := rfl
lemma rel_eval (r : L.Hom M) (P : Form X A L) (m : Model X M Z) :
    rel r P m = P (m.along r) := rfl

lemma lift_zero (P : Form X A L) : lift P 0 = P :=
  ext fun m => by rw [lift_eval, Model.lift_zero]

lemma lift_lift (P : Form X A L) (s t) : lift (lift P s) t = lift P (s+t) :=
  ext fun m => by rw [lift_eval, lift_eval, Model.lift_lift, lift_eval]

lemma lift_mono (P : Form X A L) : Monotone P.lift := by
  intro s t h Z m a ha
  have k : (m.lift s).Mor (m.lift t) .id := by
    intro _ x b hb
    rw [Mat.comp_id]
    exact m.mono (Moment.Plate.lift_mono _ x h) hb
  rw [← Mat.comp_id a]
  exact P.nat k ha

lemma mono_lift (t : ℝ) {P Q : Form X A L} (h : P ≤ Q) :
    lift P t ≤ lift Q t := fun _ m => h (m.lift t)

lemma rel_mono (r : L.Hom M) {P Q : Form X A L} (h : P ≤ Q) :
    rel r P ≤ rel r Q := fun _ m => h (m.along r)

lemma rel_id (P : Form X A L) : rel (.refl L) P = P :=
  ext fun _ => by rw [rel_eval, Model.along_id]

lemma rel_trans (r : L.Hom M) (s : M.Hom N) (P : Form X A L) :
    rel (r.trans s) P = rel s (rel r P) :=
  ext fun _ => by simp only [rel_eval, Model.along_trans]

lemma lift_atom (x : X A L) (t) :
    lift (atom x) t = atom (X.lift x t) := rfl

lemma lift_sup (P Q : Form X A L) (t) :
    lift (P ⊔ Q) t = lift P t ⊔ lift Q t := rfl

lemma lift_inf (P Q : Form X A L) (t) :
    lift (P ⊓ Q) t = lift P t ⊓ lift Q t := rfl

lemma lift_im (f : Mat A B) (P : Form X A L) (t) :
    lift (im f P) t = im f (lift P t) := rfl

lemma lift_pre (f : Mat A B) (P : Form X B L) (t) :
    lift (pre f P) t = pre f (lift P t) := rfl

lemma lift_sum (P : Form X A L) (Q : Form X B L) (t) :
    lift (sum P Q) t = sum (lift P t) (lift Q t) := rfl

lemma rel_atom (r : L.Hom M) (x : X A L) :
    rel r (atom x) = atom (X.rel r x) := rfl

lemma rel_sup (r : L.Hom M) (P Q : Form X A L) :
    rel r (P ⊔ Q) = rel r P ⊔ rel r Q := rfl

lemma rel_inf (r : L.Hom M) (P Q : Form X A L) :
    rel r (P ⊓ Q) = rel r P ⊓ rel r Q := rfl

lemma rel_im (r : L.Hom M) (f : Mat A B) (P : Form X A L) :
    rel r (im f P) = im f (rel r P) := rfl

lemma rel_pre (r : L.Hom M) (f : Mat A B) (P : Form X B L) :
    rel r (pre f P) = pre f (rel r P) := rfl

lemma rel_sum (r : L.Hom M) (P : Form X A L) (Q : Form X B L) :
    rel r (sum P Q) = sum (rel r P) (rel r Q) := rfl

lemma rel_lift (r : L.Hom M) (P : Form X A L) (t) :
    rel r (lift P t) = lift (rel r P) t :=
  ext fun _ => by simp only [lift_eval, rel_eval, Model.lift_along]

end Form
end OAI.NumberTheory.BSD.RADCOM.PP
