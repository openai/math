module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Inf.Total
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR.Complex

/-!
# Mixed bicomplex: second arrow and functoriality
-/

@[expose] public section

noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Inf.Mix

variable {R A : Type} [CommRing R] [CommRing A]
  (d : ℕ) (x : R →+* A)

abbrev band (d : ℕ) := DR.head (d+1)

abbrev omega := DR.complex (band d) x

abbrev prod := DR.prod (DR.self (band d)) x

variable (I : Type)
local notation "P" => tube d x I
local notation "S" => Basin.plain (d+1) x

lemma ext_piece {i} {z w : (P).piece i}
    (e : (band d).sees i → (P).val i z = (P).val i w) : z = w := by
  apply (P).val_inj
  by_cases h : i < d+1
  · exact e h
  have h' (z) := Basin.high_zero (Basin.bit_high ((P).graded (i:=i) z)) (Nat.le_of_not_gt h)
  rw [h', h']

def write : Forms x →+* (P).FormsQ :=
  (right d x I).map.comp (S).q

def reed (i) : (omega d x).X i →+ (P).piece i :=
  (P).build ((write d x I).toAddMonoidHom.comp DR.val)
    (fun z ↦ (right d x I).map_bit ⟨_,DR.graded z,rfl⟩)

lemma val_reed (i z) :
    (P).val i (reed d x I i z) = write d x I (DR.val z) := rfl

def route : (omega d x).Hom (P).cx where
  f := reed d x I
  comm i z := ext_piece d x I fun h ↦ by
    rw [Basin.val_d,val_reed,val_reed,DR.val_d z h]
    exact (right d x I).map_slope ((S).q (DR.val z)) |>.symm

lemma val_route (i z) :
    (P).val i ((route d x I).f i z) = write d x I (DR.val z) := rfl

lemma route_pair :
    (prod d x).Comm (P).pair (route d x I) (route d x I) (route d x I) := by
  intro i j k e z w
  exact ext_piece d x I fun h ↦ by
    rw [Basin.val_cup,val_route,val_route,val_route,DR.val_prod _ _ _ _ h,map_mul]

lemma reed_bij [IsEmpty I] (i) : Function.Bijective (reed d x I i) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro z hz
    refine DR.val_ext (fun hi ↦ ?_)
    rw [map_zero]
    have h : (S).q (DR.val z) = 0 := by
      rw [← left_right d x I ((S).q (DR.val z))]
      change (unright d x I).map (write d x I (DR.val z)) = _
      rw [← val_reed,hz,map_zero,map_zero]
    exact (Forms.mem_grade.mp (DR.graded z)).symm.trans
      (((S).q_zero (DR.val z)).mp h |>.proj_zero rfl hi)
  · intro z
    obtain ⟨w,hw,e⟩ := Basin.bit_iff.mp ((unright d x I).map_bit ((P).graded z))
    let v := DR.put (band d) i w hw (fun _ ↦ Nat.zero_le _)
    refine ⟨v,ext_piece d x I (fun hi ↦ ?_)⟩
    rw [val_reed]
    have ev : DR.val v = w := DR.val_put _ _ _ hi
    rw [ev,write,RingHom.comp_apply,e,right_left]

def dr : (omega d x).Hom (cx d x) :=
  (cos d x).aug.comp (route d x (Fin 0))

lemma qi_dr : (dr d x).QI :=
  (qi_aug d x).comp (Cx.Hom.qi_of_bijective _ (reed_bij d x (Fin 0)))

lemma dr_pair : (prod d x).Comm (pair d x) (dr d x) (dr d x) (dr d x) := by
  intro i j k e z w
  unfold dr
  rw [Cx.Hom.comp_f,AddMonoidHom.comp_apply,route_pair d x (Fin 0)]
  exact (pairCos d x).total_aug e _ _

lemma write_c (a) : write d x I (Forms.C x a) = c d x I a :=
  (right d x I).map_c _

lemma write_D (a) : write d x I (Forms.D x a) = D d x I a := by
  change (right d x I).map ((S).q (Forms.D (S).f a)) = _
  rw [← Basin.slope_c,Basin.Hom.map_D]
  rfl

variable {A' : Type} [CommRing A'] {d e} {I J : Type}
  (y : R →+* A') (φ : A →+* A') (hφ : ∀ r, φ (x r) = y r) (h : e ≤ d)

lemma move_write (g : I → J) (allow : Forms.Allows x y φ) (z) :
    (move x y φ hφ g h).map (write d x I z) =
    write e y J (Forms.map φ allow z) := by
  induction z using Forms.induction with
  | add _ _ i j => simp only [map_add,i,j]
  | sym a l =>
    induction l with
    | nil => rw [Forms.sym_nil,write_c,move_c,Forms.map_C,write_c]
    | cons b l i =>
      rw [← Forms.D_sym,map_mul,map_mul,i,write_D,move_D,
        map_mul,Forms.map_D,map_mul,write_D]

lemma move_reed (g : I → J) (allow : Forms.Allows x y φ) (l : band e ≤ band d) (i z) :
    (move x y φ hφ g h).chain.f i (reed d x I i z) =
      reed e y J i ((DR.transition l allow).f i z) :=
  ext_piece _ _ _ fun hi ↦ by
    rw [Basin.Hom.val,val_reed,val_reed,DR.val_transition _ _ _ hi,
      move_write x y φ hφ h g allow]

def post (n : ℕ) := (move x y φ hφ (id (α:=Fin n)) h).chain

def send : (cos d x).Hom (cos e y) where
  hom := post x y φ hφ h
  comm {m n} α i z := by
    apply (stage e y n).val_inj
    let a := (stage d x m).val i z
    change (face e y α).map ((move x y φ hφ id h).map a) =
      (move x y φ hφ id h).map ((face d x α).map a)
    exact (DFunLike.congr_fun
      (move_comp x y φ hφ id h y (.id A') (fun _ ↦ rfl) α le_rfl) a).trans
        (DFunLike.congr_fun
          (move_comp x x (.id A) (fun _ ↦ rfl) α le_rfl y φ hφ id h).symm a)

def map : (cx d x).Hom (cx e y) := (send x y φ hφ h).total

lemma map_single {i j n} (e' : i+j=n) (z) :
    (map x y φ hφ h).f n ((double d x).single e' z) =
      (double e y).single e' ((post x y φ hφ h (i+1)).f j z) :=
  (send x y φ hφ h).bix.total_single ..

lemma map_dr (allow : Forms.Allows x y φ) (l : band e ≤ band d) (i z) :
    (map x y φ hφ h).f i ((dr d x).f i z) =
      (dr e y).f i ((DR.transition l allow).f i z) := by
  refine ((send x y φ hφ h).total_aug i _).trans ?_
  exact congrArg ((cos e y).aug.f i)
    (move_reed x y φ hφ h id allow l i z)

lemma map_left (i z) :
    (map x y φ hφ h).f i ((left d x).f i z) =
      (left e y).f i ((step x y φ hφ dvd_rfl (Nat.succ_le_succ h)).f i z) := by
  rw [left_f,left_f,map_single]
  refine congrArg _ ((stage e y (i+1)).val_inj 0 ?_)
  rw [post,Basin.Hom.val,val_bases,val_bases,entry_step]
  exact move_base x y φ hφ id h _

lemma map_pair : (pair d x).Comm (pair e y)
    (map x y φ hφ h) (map x y φ hφ h) (map x y φ hφ h) :=
  (pairCos d x).total_comm (pairCos e y) (send x y φ hφ h)
    (send x y φ hφ h) (send x y φ hφ h) (fun _ ↦ Basin.Hom.comm _)

lemma map_id (d i z) :
    (map x x (.id A) (fun _ ↦ rfl) (le_refl d)).f i z = z := by
  induction z using Bix.induction with
  | add _ _ i j => rw [map_add,i,j]
  | single a j e z =>
    rw [map_single]
    refine congrArg _ ((stage d x (a+1)).val_inj j ?_)
    rw [post,Basin.Hom.val,move_id]
    rfl

lemma map_comp {A'' : Type} [CommRing A''] {k}
    (z : R →+* A'') (ψ : A' →+* A'') (hψ : ∀ r, ψ (y r) = z r) (l : k ≤ e)
    (i a) :
    (map y z ψ hψ l).f i ((map x y φ hφ h).f i a) =
      (map x z (ψ.comp φ) (fun _ ↦ by rw [RingHom.comp_apply,hφ,hψ]) (l.trans h)).f i a := by
  induction a using Bix.induction with
  | add _ _ i j => rw [map_add,map_add,map_add,i,j]
  | single a j b w =>
    rw [map_single,map_single,map_single]
    refine congrArg _ ((stage k z (a+1)).val_inj j ?_)
    exact DFunLike.congr_fun (move_comp x y φ hφ id h z ψ hψ id l)
      ((stage d x (a+1)).val j w)

variable (d)
lemma left_dr_zero (v : (source d x).X 0) (w : (omega d x).X 0) (a : A)
    (hw : DR.val w = Forms.C x a)
    (e : f d x (Fin 1) (entry 0 (d+1) x 0 v) =
      Env.const d (.id A) (Fin 1) a) :
    (left d x).f 0 v = (dr d x).f 0 w := by
  rw [left_f]
  let g : Δ 0 1 := .empty 1
  change _ = (double d x).single (Nat.add_zero 0)
    ((face d x g).chain.f 0 (reed d x _ 0 w))
  refine congrArg _ ((stage d x 1).val_inj 0 ?_)
  rw [val_bases,Basin.Hom.val,val_reed,hw,write_c,face,move_c]
  exact congrArg (stage d x 1).c e

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Inf.Mix

