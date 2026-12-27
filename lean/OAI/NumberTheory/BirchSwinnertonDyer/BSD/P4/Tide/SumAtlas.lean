module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Tide.Descend
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.TideSum

/-!
# Adding forms, layers, and descending readings through a finite family
-/
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Tide

universe v u₀
open CategoryTheory BSD.Bound Wide

variable {V : Type} [Nontrivial V] {v : V}
variable {C : Type u₀} [Category.{v} C] [Preadditive C]


variable {I : Type}
variable {T U : Tide V C} {K L : C}

namespace Form
open CategoryTheory.Preadditive

instance : Zero (T.Form K) := ⟨⟨fun _ _ _ => 0, by simp, by simp⟩⟩
instance : Add (T.Form K) := ⟨fun P Q =>
  ⟨fun t _ ha => P.atE t ha + Q.atE t ha, by simp [comp_add], by simp [comp_add]⟩⟩
instance : Neg (T.Form K) := ⟨fun P =>
  ⟨fun t _ ha => -P.atE t ha, by simp [comp_neg], by simp [comp_neg]⟩⟩

section
variable (P Q : T.Form K) (t : ℝ) {a} (ha : (T.X t).High a)

@[simp] theorem zero_atE : (0 : T.Form K).atE t ha = 0 := rfl
@[simp] theorem add_atE : (P + Q).atE t ha = P.atE t ha + Q.atE t ha := rfl
@[simp] theorem neg_atE : (-P).atE t ha = -P.atE t ha := rfl
end

instance : AddCommGroup (T.Form K) where
  nsmul := nsmulRec
  zsmul := zsmulRec
  zero_add _ := by ext; simp
  add_zero _ := by ext; simp
  add_assoc _ _ _ := by ext; simp [add_assoc]
  add_comm _ _ := by ext; simp [add_comm]
  neg_add_cancel _ := by ext; simp

variable (R : U.Form K)

@[simp] theorem post_zero : R.post (0 : K ⟶ L) = 0 := by ext; simp

theorem post_add (f g : K ⟶ L) : R.post (f + g) = R.post f + R.post g := by
  ext; simp [comp_add]


theorem post_sum (s : Finset I) (f : I → (K ⟶ L)) :
    R.post (∑ i ∈ s, f i) = ∑ i ∈ s, R.post (f i) :=
  map_sum (⟨⟨_, R.post_zero⟩, R.post_add⟩ : (K ⟶ L) →+ U.Form L) f s

@[simp]
theorem pre_zero : R.pre (0 : T ⟶ U) = 0 := by
  ext t a ha
  obtain ⟨b,hb,hf,_⟩ := ((0 : T ⟶ U).app t).both_high ((0 : T ⟶ U).app t) a
  rw [← R.onE_atE (0 : T ⟶ U) t ha hb hf]
  simp

theorem pre_add (f g : T ⟶ U) : R.pre (f + g) = R.pre f + R.pre g := by
  ext t a ha
  obtain ⟨b,hb,hf,hg⟩ := (f.app t).both_high (g.app t) a
  rw [← R.onE_atE (f + g) t ha hb (hf.add hg), add_atE, ← R.onE_atE f t ha hb hf,
    ← R.onE_atE g t ha hb hg, Wide.Hom.congr_onE (add_app ..),
    Wide.Hom.onE_add ha hb hf hg, add_comp]

theorem pre_sum (s : Finset I) (f : I → (T ⟶ U)) :
    R.pre (∑ i ∈ s, f i) = ∑ i ∈ s, R.pre (f i) :=
  map_sum (⟨⟨_, R.pre_zero⟩, R.pre_add⟩ : (T ⟶ U) →+ T.Form K) f s

section neg

theorem post_neg (f : K ⟶ L) : R.post (-f) = - R.post f := by
  ext; simp

theorem pre_neg (f : T ⟶ U) : R.pre (-f) = - R.pre f := by
  rw [eq_neg_iff_add_eq_zero, ← pre_add, neg_add_cancel, pre_zero]
end neg

end Form

variable {q r : ℝ} {h : q ≤ r}

namespace Step.Respects
variable {S : T.Step h} {R : U.Step h}

theorem zero (S : T.Step h) (R : U.Step h) : S.Respects R 0 := ⟨0, by simp⟩

theorem add {f g : T ⟶ U} (hf : S.Respects R f) (hg : S.Respects R g) :
    S.Respects R (f + g) :=
  ⟨hf.map + hg.map, by rw [Form.post_add, hf.read_map, hg.read_map, Form.pre_add]⟩

theorem sum (s : Finset I) {f : I → (T ⟶ U)} (hf : ∀ i, S.Respects R (f i)) :
    S.Respects R (∑ i ∈ s, f i) :=
  ⟨∑ i ∈ s, (hf i).map, by
    rw [Form.post_sum, Form.pre_sum]
    exact Finset.sum_congr rfl (fun i _ => (hf i).read_map)⟩

theorem map_sum (s : Finset I) {f : I → (T ⟶ U)} (hf : ∀ i, S.Respects R (f i)) :
    (sum s hf).map = ∑ i ∈ s, (hf i).map :=
  S.ext (by
    rw [(sum s hf).read_map, Form.post_sum, Form.pre_sum]
    exact Finset.sum_congr rfl (fun i _ => (hf i).read_map.symm))

theorem neg {f : T ⟶ U} (hf : S.Respects R f) :
    S.Respects R (-f) :=
  ⟨-hf.map, by rw [Form.post_neg, hf.read_map, Form.pre_neg]⟩

theorem sub {f g : T ⟶ U} (hf : S.Respects R f) (hg : S.Respects R g) :
    S.Respects R (f - g) := sub_eq_add_neg f g ▸ (hf.add hg.neg)

@[simp] theorem map_zero : (zero S R).map = 0 :=
  S.ext (by rw [(zero S R).read_map, Form.post_zero, Form.pre_zero])

theorem map_add {f g : T ⟶ U} (hf : S.Respects R f) (hg : S.Respects R g) :
    (hf.add hg).map = hf.map + hg.map :=
  S.ext (by rw [(hf.add hg).read_map, Form.pre_add, Form.post_add, hf.read_map, hg.read_map])

end Step.Respects

namespace Atlas.Respects
variable {A : T.Atlas} {B : U.Atlas}

theorem zero (A : T.Atlas) (B : U.Atlas) : A.Respects B 0 := fun _ => .zero ..

theorem add {f g : T ⟶ U} (hf : A.Respects B f) (hg : A.Respects B g) :
    A.Respects B (f + g) := fun h => (hf h).add (hg h)

theorem sum (s : Finset I) {f : I → (T ⟶ U)} (hf : ∀ i, A.Respects B (f i)) :
    A.Respects B (∑ i ∈ s, f i) := fun h => .sum s (fun i => hf i h)

theorem neg {f : T ⟶ U} (hf : A.Respects B f) : A.Respects B (-f) := fun h => (hf h).neg

end Atlas.Respects

variable [Finite I] (P : Pack C) {X : I → Tide V C}

namespace Step

variable (S : ∀ i, (X i).Step h)

@[instance_reducible]
def sum : (sum P X).Step h where
  K := P.sum (fun i => (S i).K)
  read := {
    atE t _ ha := P.diag (fun i => (S i).read.atE t (ha.part i))
    inc_atE _ _ _ _ _ := by simp [P.diag_comp]
    alpha_atE _ _ _ := by simp [P.diag_comp] }
  splits ha hb := by
    rw [sum_alpha]
    exact ⟨Splitting.diag P (fun i => ((S i).splits ..).some)⟩

@[simp]
theorem sum_K : (sum P S).K = P.sum (fun i => (S i).K) := rfl

@[simp]
theorem sum_read_atE (t) {a} (ha : ((Tide.sum P X).X t).High a) :
    (sum P S).read.atE t ha = P.diag (fun i => (S i).read.atE t (ha.part i)) := rfl

theorem respects_π (i : I) : (sum P S).Respects (S i) (sum.π P X i) := by
  refine ⟨P.π (fun j => (S j).K) i, ?_⟩
  ext t a ha
  rw [← (S i).read.onE_atE (sum.π P X i) t ha (ha.part i) ((Wide.sum.π_fits P _ i).refl a)]
  simp

theorem respects_ι (i : I) : (S i).Respects (sum P S) (sum.ι P X i) := by
  refine ⟨P.ι (fun j => (S j).K) i, ?_⟩
  ext t a ha
  obtain ⟨b,hb,hab⟩ := ((Tide.sum P X).X t).exists_high_ge a
  rw [← Form.inc_atE _ t ha hab, ← Form.inc_atE (Form.pre ..) t ha hab,
    ← (sum P S).read.onE_atE (sum.ι P X i) t (hb.part i) hb ((Wide.sum.ι_fits P _ i).refl b)]
  congr 1
  simp

end Step

namespace Atlas
variable (A : ∀ i, (X i).Atlas)

@[instance_reducible]
def sum : (sum P X).Atlas where
  step h := Step.sum P (fun i => (A i).step h)
  nested h k hq hr := ⟨P.diag (fun i => (A i).proj h k hq hr), fun _ _ _ => by
    simp [P.diag_comp]⟩

theorem respects_π (i : I) : (sum P A).Respects (A i) (sum.π P X i) :=
  fun h => Step.respects_π P (fun j => (A j).step h) i

theorem respects_ι (i : I) : (A i).Respects (sum P A) (sum.ι P X i) :=
  fun h => Step.respects_ι P (fun j => (A j).step h) i

theorem respects_of_ι (B : U.Atlas) (f : Tide.sum P X ⟶ U)
    (hf : ∀ i, (A i).Respects B (sum.ι P X i ≫ f)) :
    (sum P A).Respects B f := by
  let := Fintype.ofFinite I
  rw [← Category.id_comp f, ← sum.total, Preadditive.sum_comp]
  simp only [Category.assoc]
  exact fun {_ _} h => Respects.sum _ (fun i => Respects.comp (respects_π P A i) (hf i)) h

theorem respects_of_π (B : U.Atlas) (f : U ⟶ Tide.sum P X)
    (hf : ∀ i, B.Respects (A i) (f ≫ sum.π P X i)) :
    B.Respects (sum P A) f := by
  let := Fintype.ofFinite I
  rw [← Category.comp_id f, ← sum.total, Preadditive.comp_sum]
  simp only [← Category.assoc]
  exact fun {_ _} h => Respects.sum _ (fun i => Respects.comp (hf i) (respects_ι P A i)) h

section retract
variable [Fintype I]

structure Lines (A : ∀ i, (X i).Atlas) (U : Tide V C) where
  toLane (i : I) : X i ⟶ U
  fromLane (i : I) : U ⟶ X i
  total : ∑ i, fromLane i ≫ toLane i = 𝟙 _
  comp (i j : I) : (A i).Respects (A j) (toLane i ≫ fromLane j)
  reg : U.Regular
  berth {q r : ℝ} (h : q ≤ r) : U.Berth h

namespace Lines
variable {A} (L : Lines A U)

def retract : Retract (sum P A) U where
  f := sum.desc P L.toLane
  g := sum.lift P L.fromLane
  ret := by
    rw [← Category.id_comp (sum.desc ..), ← sum.total,
      Preadditive.sum_comp, Preadditive.comp_sum]
    simp [L.total]
  comp := by
    refine fun {_ _} h => respects_of_ι P A _ _ (fun i {_ _} k => respects_of_π P A _ _ (fun j => ?_) k) h
    simp only [sum.ι_desc_assoc, Category.assoc, sum.lift_π]
    exact fun h => L.comp _ _ h
  reg := L.reg
  berth := L.berth

@[instance_reducible]
def atlas : U.Atlas := (L.retract P).atlas

theorem atlas_K (h : q ≤ r) : (L.atlas P).K h = (L.berth h).K := rfl

theorem read_at (h : q ≤ r) :
    ((L.atlas P).read h).atE r (L.berth h).hr = (L.berth h).π :=
  (L.retract P).read_at h

theorem respects_to (i : I) : (A i).Respects (L.atlas P) (L.toLane i) := by
  rw [← sum.ι_desc P i L.toLane]
  exact fun {_ _} h => (respects_ι P A i h).comp ((L.retract P).respects_f h)

theorem respects_from (i : I) : (L.atlas P).Respects (A i) (L.fromLane i) := by
  rw [← sum.lift_π P i L.fromLane]
  exact fun {_ _} h => ((L.retract P).respects_g h).comp (respects_π P A i h)

end Lines
end retract
end Atlas
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Tide
