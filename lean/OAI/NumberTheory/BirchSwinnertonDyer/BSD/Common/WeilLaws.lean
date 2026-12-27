module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.DualWeil
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FrameGrid.Interchange
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Biext.GridMap
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FrameGrid.Graph.GraphOps

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

namespace FrameGrid

variable {R A B : Type} [CommRing R] [AddCommGroup A] [AddCommGroup B]
  (P : FrameGrid R A B) {x y : P.E} {ι : Type} [Fintype ι]

variable {n : ℕ}

theorem weil_eq {r s : Rˣ}
    (h : P.h.mul n x = r • P.h.zero (P.snd x))
    (k : P.v.mul n x = s • P.v.zero (P.fst x)) :
    P.weil n x = r / s := by
  rw [weil, ← P.eq_ratio r h.symm, ← P.eq_ratio s k.symm]

theorem h_mul_unit (h : n • P.fst x = 0) :
    ∃ r : Rˣ, P.h.mul n x = r • P.h.zero (P.snd x) :=
  ⟨_, (P.ratio_smul (by simp [h]) (by simp)).symm⟩

theorem v_mul_unit (h : n • P.snd x = 0) :
    ∃ r : Rˣ, P.v.mul n x = r • P.v.zero (P.fst x) := P.flip.h_mul_unit h

theorem weil_flip (h : n • P.fst x = 0) (k : n • P.snd x = 0) :
    P.flip.weil n x = (P.weil n x)⁻¹ := by
  obtain ⟨_,r⟩ := P.h_mul_unit h
  obtain ⟨_,s⟩ := P.v_mul_unit k
  rw [P.weil_eq r s, inv_div]
  exact P.flip.weil_eq s r

theorem weil_congr (h : n • P.fst x = 0) (k : n • P.snd x = 0)
    (e : P.fst x = P.fst y) (e' : P.snd x = P.snd y) :
    P.weil n x = P.weil n y := by
  obtain ⟨t,rfl⟩ := (P.torsor e.symm e'.symm).exists
  obtain ⟨_,r⟩ := P.h_mul_unit h
  obtain ⟨_,s⟩ := P.v_mul_unit k
  rw [P.weil_eq r s, ← mul_div_mul_left_eq_div _ _ (t ^ n)]
  exact (P.weil_eq (by simp [r,mul_smul]) (by simp [s,mul_smul])).symm

theorem weil_h_add (e : P.snd x = P.snd y) (h : n • P.fst x = 0)
    (h' : n • P.fst y = 0) (k : n • P.snd x = 0) :
    P.weil n (P.h.add x y) = P.weil n x * P.weil n y := by
  obtain ⟨_,r⟩ := P.h_mul_unit h
  obtain ⟨_,s⟩ := P.v_mul_unit k
  obtain ⟨_,r'⟩ := P.h_mul_unit h'
  obtain ⟨_,s'⟩ := P.v_mul_unit (show n • P.snd y = 0 by rwa [← e])
  rw [P.weil_eq r s, P.weil_eq r' s', div_mul_div_comm]
  apply P.weil_eq
  · rw [P.h.mul_add _ e, r, r']
    simp [e,P.h_add_smul]
  · rw [P.vmul_hadd _ e, s, s']
    simp [e,P.h_add_smul]

theorem weil_level (m : ℕ) (h : (n*m) • P.fst x = 0) (k : n • P.snd x = 0) :
    P.weil n (P.h.mul m x) = P.weil (n*m) x := by
  obtain ⟨r,u⟩ := P.h_mul_unit h
  obtain ⟨s,v⟩ := P.v_mul_unit k
  trans r / s ^ m
  · apply P.weil_eq
    · rw [P.h.mul_mul, ← Nat.cast_mul, u]
      simp
    · rw [← P.hmul_vmul, v]
      simp
  · symm
    refine P.weil_eq u ?_
    rw [Nat.cast_mul, mul_comm, ← P.v.mul_mul, v]
    simp

namespace Graph
variable {P} {C D : Type} [AddCommGroup C] [AddCommGroup D] {Q : FrameGrid R C D}

theorem weil {f : A →+ C} {g : D →+ B} (u : P.Graph Q f g) {z : Q.E} (e : u.rel x z)
    (h : n • P.fst x = 0) (k : n • Q.snd z = 0) :
    P.weil n x = Q.weil n z := by
  unfold FrameGrid.weil
  congr 1
  · rw [u.snd e]
    exact u.ratio (u.mul_h _ e) (u.zero_h _) (by simp [h]) (by simp)
  · rw [u.fst e]
    exact u.ratio (u.mul_v _ e) (u.zero_v _) (by simp) (by simp [k])

end Graph
end FrameGrid

namespace Biext
variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
  [IsLocalRing S] [IsLocalRing T] {A B : GS R}
  (P : Biext A B)
  {f : R →+* S} {g : R →+* T} {n : ℕ}
  {a a' : A.pt f} {b b' : B.pt f}

theorem weil_eq {x : (P.obj f).E} (ex : (P.obj f).fst x = a) (ey : (P.obj f).snd x = b)
    (ha : n • a = 0) (hb : n • b = 0) :
    P.weil f n a b = (P.obj f).weil n x := by
  unfold weil
  apply FrameGrid.weil_congr <;> simp [ha,hb,ex,ey]

theorem weil_add_left (ha : n • a = 0) (ha' : n • a' = 0) (hb : n • b = 0) :
    P.weil f n (a+a') b = P.weil f n a b * P.weil f n a' b := by
  let x := (P.obj f).h.add (P.pick a b) (P.pick a' b)
  rw [P.weil_eq (x:=x) (by simp [x]) (by simp [x]) (by rw [smul_add,ha,ha',add_zero]) hb]
  exact (P.obj f).weil_h_add (by simp) (by simp [ha]) (by simp [ha']) (by simp [hb])

theorem weil_flip (ha : n • a = 0) (hb : n • b = 0) :
    P.flip.weil f n b a = (P.weil f n a b)⁻¹ :=
  (P.flip.weil_eq (x:=P.pick a b) (P.snd_pick ..) (P.fst_pick ..) hb ha).trans
    ((P.obj f).weil_flip (by simp [ha]) (by simp [hb]))

theorem weil_add_right (ha : n • a = 0) (hb : n • b = 0) (hb' : n • b' = 0) :
    P.weil f n a (b+b') = P.weil f n a b * P.weil f n a b' := by
  have hbb : n • (b+b') = 0 := by rw [smul_add,hb,hb',add_zero]
  rw [← inv_inj, ← P.weil_flip ha hbb, P.flip.weil_add_left hb hb' ha, P.weil_flip ha hb,
    P.weil_flip ha hb', mul_inv]

theorem weil_zero_left (hb : n • b = 0) : P.weil f n 0 b = 1 := by
  simpa using P.weil_add_left (smul_zero _) (smul_zero _) hb

theorem weil_zero_right (ha : n • a = 0) : P.weil f n a 0 = 1 := by
  simpa using P.weil_add_right ha (smul_zero _) (smul_zero _)

theorem weil_nsmul_left (ha : n • a = 0) (hb : n • b = 0) (m : ℕ) :
    P.weil f n (m • a) b = P.weil f n a b ^ m := by
  induction m with
  | zero => simp [P.weil_zero_left hb]
  | succ m ih =>
    have h : n • (m • a) = 0 := by rw [smul_comm,ha,smul_zero]
    rw [succ_nsmul,P.weil_add_left h ha hb,ih,pow_succ]

theorem weil_nsmul_right (ha : n • a = 0) (hb : n • b = 0) (m : ℕ) :
    P.weil f n a (m • b) = P.weil f n a b ^ m := by
  induction m with
  | zero => simp [P.weil_zero_right ha]
  | succ m ih =>
    have h : n • (m • b) = 0 := by rw [smul_comm,hb,smul_zero]
    rw [succ_nsmul,P.weil_add_right ha h hb,ih,pow_succ]

theorem weil_pow (ha : n • a = 0) (hb : n • b = 0) :
    P.weil f n a b ^ n = 1 := by
  rw [← P.weil_nsmul_left ha hb,ha,P.weil_zero_left hb]

theorem weil_level_left (m : ℕ) (ha : (n*m) • a = 0) (hb : n • b = 0) :
    P.weil f n (m • a) b = P.weil f (n*m) a b :=
  (P.weil_eq (x:=(P.obj f).h.mul m (P.pick a b)) (by simp) (by simp)
    (by rw [← mul_smul,ha]) hb).trans
    ((P.obj f).weil_level m (by simp [ha]) (by simp [hb]))

theorem weil_level_right (m : ℕ) (ha : n • a = 0) (hb : (n*m) • b = 0) :
    P.weil f n a (m • b) = P.weil f (n*m) a b := by
  rw [← inv_inj, ← P.weil_flip ha (by rw [← mul_smul,hb]),
    P.flip.weil_level_left m hb ha]
  exact P.weil_flip (by rw [mul_comm,mul_smul,ha,smul_zero]) hb

theorem weil_level (m : ℕ) (ha : (n*m) • a = 0) (hb : (n*m) • b = 0) :
    P.weil f n (m • a) (m • b) = P.weil f (n*m) a b ^ m := by
  rw [P.weil_level_left m ha (by rw [← mul_smul,hb]),P.weil_nsmul_right ha hb]

theorem weil_map (i : S →+* T) (e : i.comp f = g)
    (ha : n • a = 0) (hb : n • b = 0) :
    P.weil g n (A.map i e a) (B.map i e b) = Units.map i.toMonoidHom (P.weil f n a b) := by
  refine (P.weil_eq (x:=P.map i e (P.pick a b)) (by simp) (by simp)
    (by rw [← map_nsmul,ha,map_zero]) (by rw [← map_nsmul,hb,map_zero])).trans ?_
  unfold weil FrameGrid.weil
  rw [map_div, P.map_ratio i e (by simp [ha]) (by simp),
    P.map_ratio i e (by simp) (by simp [hb])]
  simp

open CategoryTheory

variable {P}

theorem IsAdjoint.weil {C D : GS R} {Q : Biext C D} {u : A ⟶ C} {v : D ⟶ B}
    (w : P.IsAdjoint Q u v) {d : D.pt f} (ha : n • a = 0) (hd : n • d = 0) :
    Q.weil f n (u.app f a) d = P.weil f n a (v.app f d) := by
  obtain ⟨w⟩ := w
  obtain ⟨y,yd,h⟩ := ((w.graph f).forth (P.pick a (v.app f d)) d (by simp)).exists
  refine (Q.weil_eq (x:=y) (by rw [(w.graph f).fst h]; simp) yd
    (by rw [← map_nsmul,ha,map_zero]) hd).trans ?_
  exact ((w.graph f).weil h (by simp [ha]) (by rw [yd,hd])).symm

end Biext
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
