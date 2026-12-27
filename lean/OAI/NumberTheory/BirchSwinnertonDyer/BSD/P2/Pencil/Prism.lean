module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Geo
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil.Tight
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Offers
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.GeoFull
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.GeoExists

/-!
## Changing pencils
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

@[expose] public noncomputable section
namespace BSD.P2.Pencil

/-- BG coordinates on the `k`-Veronese of `P` (typically for a new pair
of sections). We identify points and homogeneous sections; Taylor
series can differ but orders are preserved. -/
structure Prism (P : Pencil) (k : ℕ) where
  Q : Pencil
  pos : 0 < k
  full : Q.IsFull
  deg : Q.deg = k * P.deg
  card (n) : Fintype.card (Q.HMon n) = Fintype.card (P.HMon (k*n))
  point : P.Point ≃ Q.Point
  send (n : ℕ) : P.USec →ₗ[Qbar] Q.USec
  back (n : ℕ) : Q.USec →ₗ[Qbar] P.USec
  at_send {n s} : P.At (k*n) s → Q.At n (send n s)
  at_back {n s} : Q.At n s → P.At (k*n) (back n s)
  back_send {n s} : P.At (k*n) s → back n (send n s) = s
  send_back {n s} : Q.At n s → send n (back n s) = s
  order_back {n s} : Q.At n s → ∀ x, (back n s).order () x = s.order () (point x)
  back_mul {m n s t} : Q.At m s → Q.At n t → back (m+n) (s*t) = back m s * back n t

namespace Prism

variable {P : Pencil} {k : ℕ} (p : Prism P k)

def native (h : P.IsFull) : Prism P 1 where
  Q := P
  pos := Nat.one_pos
  full := h
  deg := (one_mul _).symm
  card := by simp
  point := Equiv.refl _
  send _ := LinearMap.id
  back _ := LinearMap.id
  at_send := by simp
  at_back := by simp
  back_send _ := rfl
  send_back _ := rfl
  order_back _ _ := rfl
  back_mul _ _ := rfl

variable {m n : ℕ}

lemma order_send {s} (h : P.At (k*n) s) (x) :
    (p.send n s).order () (p.point x) = s.order () x := by
  rw [← p.order_back (p.at_send h), p.back_send h]

lemma send_mul {s t} (hs : P.At (k*m) s) (ht : P.At (k*n) t) :
    p.send (m+n) (s*t) = p.send m s * p.send n t := by
  have h := p.send_back (n := m+n) ((p.at_send hs).mul (p.at_send ht))
  rwa [p.back_mul (p.at_send hs) (p.at_send ht), p.back_send hs, p.back_send ht] at h

lemma ne_back {s} (h : p.Q.At n s) (hs : s ≠ 0) : p.back n s ≠ 0 := by
  intro e; apply hs
  rw [← p.send_back h,e,map_zero]

lemma zeros_back {s} (h : p.Q.At n s) (hs : s ≠ 0) (x) :
    (p.back n s).zeros x = s.zeros (p.point x) := by
  rw [← _root_.ENat.natCast_inj, (p.at_back h).zeros_eq (p.ne_back h hs), p.order_back h, h.zeros_eq hs]

/-- First new pencil coordinate. -/
def S := p.back 1 p.Q.uX
/-- Second new pencil coordinate. -/
def T := p.back 1 p.Q.uY

lemma at_S : P.At k p.S := by simpa using! p.at_back p.Q.pure_uX
lemma at_T : P.At k p.T := by simpa using! p.at_back p.Q.pure_uY
lemma ne_S : p.S ≠ 0 := p.ne_back p.Q.pure_uX p.Q.uX_ne_zero
lemma ne_T : p.T ≠ 0 := p.ne_back p.Q.pure_uY p.Q.uY_ne_zero

def U (z : Qbar) := p.back 1 (p.Q.linearForm z)

lemma U_eq (z) : p.U z = p.S - z • p.T := by
  rw [U,S,T,linearForm,map_sub,map_smul]

lemma at_U (z) : P.At k (p.U z) := by simpa using! p.at_back (p.Q.pure_linearForm z)
lemma ne_U (z) : p.U z ≠ 0 := p.ne_back (p.Q.pure_linearForm z) (p.Q.linearForm_ne_zero z)

end Prism

-- Construction

open Common Common.LineBundle
section
variable {X : Curve Qbar} {L : LineBundle X.toSch} {x y : L.Section}
  (G : GPencilData X L x y)

private def real (d : ℕ) : G.P.USec →ₗ[Qbar] (L^d).Section :=
  (G.sections d).toLinearMap ∘ₗ
    LinearMap.pi (fun m : G.P.HMon d => Finsupp.lapply m.1) ∘ₗ G.P.uEquiv.toLinearMap

private lemma real_uSec {d} (s : (L^d).Section) : real G d (G.uSec d s) = s := by
  change G.sections d (fun m => (G.uSec d s).uni m.1) = s
  simp [G.uni_uSec, G.P.inflate_hMon]

private lemma ext_sec {d} {s t} (hs : G.P.At d s) (ht : G.P.At d t)
    (he : ∀ p, G.P.uExpansion (G.points p) s = G.P.uExpansion (G.points p) t) : s = t := by
  obtain ⟨_,rfl⟩ := G.exists_uSec hs
  obtain ⟨_,rfl⟩ := G.exists_uSec ht
  let p := G.points.symm Classical.ofNonempty
  specialize he p
  rw [G.uExpansion_uSec, G.uExpansion_uSec] at he
  rw [G.taylor_injective _ _ he]

private lemma uSec_x : G.uSec 1 (x.pow 1) = G.P.uX := by
  apply ext_sec G (G.pure_uSec _) G.P.pure_uX
  intro p
  simp [G.uExpansion_uSec,uX,G.tX]
  exact (Total.read_pow ⟨(G.param p).arc,G.frame p⟩ x 1).trans (pow_one _)

private lemma uSec_y : G.uSec 1 (y.pow 1) = G.P.uY := by
  apply ext_sec G (G.pure_uSec _) G.P.pure_uY
  intro p
  simp [G.uExpansion_uSec,uY,G.tY]
  exact (Total.read_pow ⟨(G.param p).arc,G.frame p⟩ y 1).trans (pow_one _)

variable {k : ℕ} {a b : (L^k).Section}
  (H : GPencilData X (L^k) a b)
  {m n : ℕ}

private lemma expansion (s : ((L^k)^n).Section) (p) :
    G.P.uExpansion (G.points p) (G.uSec (k*n) ((Iso.powMul _ _ _).sections s)) =
    (Total.pow ⟨(G.param p).arc,G.frame p⟩ k).read s := by
  rw [G.uExpansion_uSec]
  exact Total.read_powMul ⟨(G.param p).arc,G.frame p⟩ _

private def forw (n : ℕ) :=
  H.uSec n ∘ₗ (Iso.powMul L k n).sections.symm.toLinearMap ∘ₗ real G (k*n)
private def rev (n : ℕ) :=
  G.uSec (k*n) ∘ₗ (Iso.powMul L k n).sections.toLinearMap ∘ₗ real H n

private lemma forw_uSec (s) :
    forw G H n (G.uSec (k*n) s) = H.uSec n ((Iso.powMul L k n).sections.symm s) := by
  simp [forw,real_uSec]
private lemma rev_uSec (s) :
    rev G H n (H.uSec n s) = G.uSec (k*n) ((Iso.powMul L k n).sections s) := by
  simp [rev,real_uSec]

private lemma rev_one (s) :
    rev G H 1 (H.uSec 1 (s.pow 1)) = G.uSec k s := by
  rw [rev_uSec]
  apply ext_sec G (G.pure_uSec _) (by simpa using G.pure_uSec s)
  intro p
  rw [expansion, G.uExpansion_uSec, Total.read_pow, pow_one]
  rfl

private lemma rev_mul {s t} (hs : H.P.At m s) (ht : H.P.At n t) :
    rev G H (m+n) (s*t) = rev G H m s * rev G H n t := by
  obtain ⟨_,rfl⟩ := H.exists_uSec hs
  obtain ⟨_,rfl⟩ := H.exists_uSec ht
  rw [← H.uSec_gmul, rev_uSec, rev_uSec, rev_uSec]
  apply ext_sec G (G.pure_uSec _) _
  · intro p; rw [map_mul,expansion,expansion,expansion,Total.read_gmul]
  · rw [mul_add]
    exact (G.pure_uSec _).mul (G.pure_uSec _)

private lemma from_geo (hk : 0 < k) (H : GPencilData X (L^k) a b) :
    ∃ p : Prism G.P k, p.S = G.uSec k a ∧ p.T = G.uSec k b := by
  have deg : H.P.deg = k * G.P.deg := by
    have : (H.P.deg : ℤ) = k * (G.P.deg : ℤ) := by rw [H.deg_eq,G.deg_eq,degree_pow]
    exact_mod_cast this
  have card n : Fintype.card (H.P.HMon n) = Fintype.card (G.P.HMon (k*n)) := by
    simpa [Module.finrank_pi] using ((H.sections n).trans
      ((Iso.powMul L k n).sections.trans (G.sections (k*n)).symm)).finrank_eq
  let p : Prism G.P k :=
    { Q := H.P
      pos := hk
      full := H.isFull
      deg := deg
      card := card
      point := G.points.symm.trans H.points
      send := forw G H
      back := rev G H
      at_send := fun _ => H.pure_uSec _
      at_back := fun _ => G.pure_uSec _
      back_send := by
        intro n s h
        obtain ⟨_,rfl⟩ := G.exists_uSec h
        rw [forw_uSec,rev_uSec,LinearEquiv.apply_symm_apply]
      send_back := by
        intro n s h
        obtain ⟨_,rfl⟩ := H.exists_uSec h
        rw [rev_uSec,forw_uSec,LinearEquiv.symm_apply_apply]
      order_back := by
        intro n s h t
        obtain ⟨_,rfl⟩ := H.exists_uSec h
        obtain ⟨_,rfl⟩ := G.points.surjective t
        rw [rev_uSec,Equiv.trans_apply,Equiv.symm_apply_apply,G.P.order_unit,H.P.order_unit,
          G.order_uSec,H.order_uSec,Iso.order_sections]
      back_mul := rev_mul G H }
  refine ⟨p, ?_, ?_⟩
  · change rev G H 1 H.P.uX = _
    rw [← uSec_x H,rev_one]
  · change rev G H 1 H.P.uY = _
    rw [← uSec_y H,rev_one]

end

lemma IsGeom.prism {P : Pencil} (h : P.IsGeom) {k : ℕ} (hk : 0 < k)
    {a b : P.USec} (ha : P.At k a) (hb : P.At k b)
    (hsep : ∀ x, a.order () x = 0 ∨ b.order () x = 0) :
    ∃ p : Prism P k, p.S = a ∧ p.T = b := by
  obtain ⟨G,rfl⟩ := h
  obtain ⟨a,rfl⟩ := G.exists_uSec ha
  obtain ⟨b,rfl⟩ := G.exists_uSec hb
  obtain ⟨H⟩ := GPencilData.exists G.X (G.L^k) a b
    (by rw [degree_pow,← G.deg_eq]; have := G.P.deg_pos; positivity)
    (fun p => by
      rw [← Section.order_eq_zero, ← Section.order_eq_zero, ← G.order_uSec, ← G.order_uSec,
        ← G.P.order_unit, ← G.P.order_unit]
      exact hsep _)
  exact from_geo G.toGPencilData hk H

open Finset

/-- We need the auxiliary generator weight bound uniform. This follows
immediately from the dimensions. -/
lemma Prism.start_le {P : Pencil} {k} (p : Prism P k) (g : p.Q.Gen) :
    p.Q.start g ≤ P.very := by
  let n := univ.sup P.start
  have hn : n ≤ k*n := by simpa using Nat.mul_le_mul_right n p.pos
  have hc : Fintype.card (p.Q.HMon (n+1)) =
      Fintype.card (p.Q.HMon n) + p.Q.deg := by
    rw [p.card,p.card,p.deg,mul_add,mul_one,P.card_hMon_add _ _ hn]
  rw [card_hMon,card_hMon,show p.Q.deg = ∑ _ : p.Q.Gen, 1 by simp [PencilData.deg],
    ← sum_add_distrib] at hc
  have := (sum_eq_sum_iff_of_le (by intros; omega)).mp hc g (mem_univ _)
  change _ ≤ 2*(n+1)
  omega

end BSD.P2.Pencil

end

/-!
## Costs of changing pencils
-/

public noncomputable section

namespace BSD.P2
open Filter
open Pole (H H_nonneg isPin_H)

namespace Pencil

lemma mul_fee (P : Pencil) : P.lFee.IsFee := ⟨P.lFee_nonneg,P.lFee_pin⟩

variable {P Q : Pencil} {F : Level} {p q : Pole}

namespace Tint
variable {s t : P.USec}

lemma tight (h : P.Tint F p s) : P.Tight s p := h.bound

lemma mono (h : P.Tint F p s) (le : p ≤ q) : P.Tint F q s := ⟨h.tight.mono le,h.level⟩
lemma mon {m} : P.Tint F 0 (P.uMon m) := ⟨Tight.mon,.ofMon⟩
lemma zero : P.Tint F p 0 := ⟨Tight.zero,.zero⟩
lemma mul (hs : P.Tint F p s) (ht : P.Tint F q t) (h : P.AtLevel F) :
    P.Tint F (P.lFee+p+q) (s*t) :=
  ⟨hs.tight.mul ht.tight,hs.level.mul (fun _ => h) ht.level⟩
lemma sub (hs : P.Tint F p s) (ht : P.Tint F p t) : P.Tint F (p+H) (s-t) :=
  ⟨hs.tight.sub ht.tight,hs.level.sub ht.level⟩
lemma neg (hs : P.Tint F p s) : P.Tint F p (-s) :=
  ⟨fun v => by rw [Sec.l1_neg]; exact hs.tight v, hs.level.neg⟩
lemma add (hs : P.Tint F p s) (ht : P.Tint F p t) : P.Tint F (p+H) (s+t) := by
  simpa using hs.sub ht.neg

end Tint

namespace Tints
variable {d : ℕ} {f : P.USec →ₗ[Qbar] Q.USec}
lemma mono (h : Tints f d F p) (le : p ≤ q) : Tints f d F q :=
  fun m => (h m).mono le
open Real in
lemma run (h : Tints f d F p) {s} (hs : P.At d s) (ht : P.Tint F q s) :
    Q.Tint F (p+q) (f s) := by
  have key m (hm : m ∈ s.support) : Q.Tint F p (f (Sec.ofMon _ m)) := by
    rw [P.ofMon_unit]
    exact h ⟨_,hs.ws (by rw [Sec.uni_apply]; exact Finsupp.mem_support_iff.mp hm)⟩
  constructor
  · intro v
    rw [Pole.add_apply,exp_add]
    exact (Sec.l1_map_le v f s (exp_nonneg _) (fun m hm => (key m hm).tight v)).trans
      (mul_le_mul_of_nonneg_left (ht.tight v) (exp_nonneg _))
  · rw [← s.sum_ofMon,map_sum]
    exact Sec.AtLevel.sum (fun m hm => by
      rw [map_smul]
      exact (key m hm).level.smul (ht.level m))

end Tints

private lemma self_le_exp (x) : x ≤ Real.exp x :=
  (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)

open Pole in
lemma exists_l1_bound (s : P.USec) :
    ∃ p : Pole, 0 ≤ p ∧ p.IsPin ∧
      (∀ v, s.l1 v ≤ Real.exp (p (.inl v))) ∧
      (∀ v : AbsPlace, ¬v.IsArch → P.WholeAt v s → p (.inl v) = 0) := by
  obtain ⟨r,h⟩ := Sec.l1_bdd s
  let p := ∑ m ∈ s.support, (growth (s.coeff m))⁺
  refine ⟨(r⁺ • H) ⊔ p, le_trans (smul_nonneg (posPart_nonneg _) H_nonneg) le_sup_left,
    (isPin_H.smul _).sup (.sum (fun _ _ => (isPin_growth _).sup .zero)), ?_, ?_⟩
  · intro v
    by_cases hv : v.IsArch
    · refine (h v).trans (le_trans ?_ (self_le_exp _))
      simp only [sup_apply, smul_apply, H_inl, _root_.ite_eq_left hv, mul_one]
      exact le_trans (show r ≤ r⁺ from le_sup_left) le_sup_left
    rw [Sec.l1_le_iff v (AbsPlace.nonarch hv)]
    intro m
    by_cases hm : s.coeff m = 0
    · simp [hm, Real.exp_nonneg]
    have le : (growth (s.coeff m))⁺ ≤ p :=
      Finset.single_le_sum (f := fun m => (growth (s.coeff m))⁺)
        (fun _ _ => posPart_nonneg _) ((s.mem_support _).mpr hm)
    exact ((fits_posPart_growth _).mono (le.trans le_sup_right)) v
  · intro v hv hs
    simp [p,H_inl,hv,growth_inl]
    refine Finset.sum_nonpos (fun m _ => sup_le (Real.log_nonpos (v.abs.nonneg _) ?_) le_rfl)
    simpa [Sec.uni_apply] using hs (m ())

lemma exists_tint {I : Type*} [Finite I] (s : I → P.USec) :
    ∃ p : Pole, p.IsFee ∧
      (∀ v : AbsPlace, ¬v.IsArch → (∀ i, P.WholeAt v (s i)) → p (.inl v) = 0) ∧
      ∀ᶠ F in atTop, ∀ i, P.Tint F p (s i) := by
  let := Fintype.ofFinite I
  choose p hn hp hb hz using fun i => exists_l1_bound (s i)
  refine ⟨∑ i, p i, ⟨Finset.sum_nonneg (fun _ _ => hn _), .sum (fun _ _ => hp _)⟩, ?_, ?_⟩
  · intro v hv hs
    rw [Pole.sum_apply]; exact Finset.sum_eq_zero (fun _ _ => hz _ v hv (hs _))
  · rw [eventually_all]
    intro i
    filter_upwards [(s i).eventually_atLevel] with F h
    exact (Tint.mk (hb i) h).mono (Finset.single_le_sum (fun i _ => hn i) (Finset.mem_univ i))

private abbrev keyMon (P : Pencil) (n : ℕ) (i : Bool) : P.Mon :=
  match i with
  | false => P.mOne.shift n 0
  | true => P.mOne.shift 0 n

private lemma peel (P : Pencil) (n d : ℕ)
    (hn : P.very + 2*d ≤ n) (m : P.HMon n) :
    ∃ i, ∃ g : P.HMon (n-d),
      P.uMon m.1 = P.uMon g.1 * P.uMon (keyMon P d i) := by
  have shift (m : P.Mon) (x y) :
      P.uMon (m.shift x y) = P.uMon m * P.uMon (P.mOne.shift x y) :=
    Sec.ofMon_shift _ (fun _ => x) (fun _ => y)
  rcases m with ⟨⟨g,x,y⟩,hw⟩
  change P.start g + x + y = n at hw
  have := Finset.le_sup (f := P.start) (Finset.mem_univ g)
  unfold very at hn
  by_cases h : d ≤ x
  · obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le h
    refine ⟨false, ⟨⟨g,x,y⟩,by simp only [PencilData.weight]; omega⟩, ?_⟩
    simpa [PencilMon.shift,add_comm] using! shift ⟨g,x,y⟩ d 0
  · obtain ⟨y,rfl⟩ := Nat.exists_eq_add_of_le (show d ≤ y by omega)
    refine ⟨true, ⟨⟨g,x,y⟩,by simp only [PencilData.weight]; omega⟩, ?_⟩
    simpa [PencilMon.shift,add_comm] using! shift ⟨g,x,y⟩ 0 d

private lemma rec_cost {k d : ℕ} (hk : 0 < k) (hd : k ≤ d) {v : AbsPlace} (hv : ¬v.IsArch)
    (f : ℕ → P.USec →ₗ[Qbar] Q.USec)
    (hf : ∀ ⦃n s t⦄, P.At (k*n) s → P.At k t → f (n+1) (s*t) = f n s * f 1 t)
    (s : Bool → P.USec) (hs : ∀ i, P.At k (s i))
    (hw : ∀ i, Q.WholeAt v (f 1 (s i)))
    (step : ∀ i, ∃ a b, P.uMon (keyMon P d i) = s false * a + s true * b ∧
      P.At (d-k) a ∧ P.At (d-k) b ∧ P.WholeAt v a ∧ P.WholeAt v b) :
    ∃ p q : Pole, p.IsFee ∧ q.IsFee ∧ p (.inl v) = 0 ∧
      ∀ᶠ F in atTop, ∀ n, Tints (f n) (k*n) F ((n : ℝ) • p + q) := by
  choose a b eq ha hb wa wb using step
  obtain ⟨r,hr,zr,er⟩ := exists_tint (fun i : Bool × Bool => if i.1 then a i.2 else b i.2)
  obtain ⟨t,ht,zt,et⟩ := exists_tint (fun i => f 1 (s i))
  let N := P.very + 2*d
  obtain ⟨q,hq,_,eq'⟩ := exists_tint (fun i : (n : Fin N) × P.HMon (k*n) =>
    f i.1 (P.uMon i.2.1))
  let p := Q.lFee + P.lFee + r + t + H
  have hp : p.IsFee := (((Q.mul_fee.add P.mul_fee).add hr).add ht).add .arch
  refine ⟨p,q,hp,hq,?_,?_⟩
  · specialize zr v hv (fun _ => by split <;> simp [wa, wb])
    simp [p,lFee_nonarch _ _ hv,zr,zt v hv hw,Pole.H_inl,hv]
  filter_upwards [er,et,eq',P.eventually_atLevel,Q.eventually_atLevel] with F R T B P' Q'
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro m
    by_cases hn : n < N
    · exact (B ⟨⟨n,hn⟩,m⟩).mono (le_add_of_nonneg_left
        (smul_nonneg (Nat.cast_nonneg n) hp.nonneg))
    cases n with
    | zero => unfold N at hn; omega
    | succ n =>
      specialize ih n (by omega)
      have hi : P.very + 2*d ≤ k*(n+1) :=
        (not_lt.mp hn).trans (by simpa using Nat.mul_le_mul_right (n+1) hk)
      obtain ⟨i,g,hg⟩ := peel _ _ _ hi m
      let u := P.uMon g.1
      have hu : P.At (k*(n+1)-d) u := by simpa [g.2] using! P.pure_uMon g.1
      have part j c (hc : P.At (d-k) c) (h : P.Tint F r c) :
          Q.Tint F (Q.lFee + ((n : ℝ) • p + q + (P.lFee+0+r)) + t)
            (f (n+1) (u * (s j * c))) := by
        have hc' : P.At (k*n) (u*c) := by
          have e : k*(n+1)-d+(d-k) = k*n := by rw [mul_add,mul_one] at hi ⊢; omega
          rw [← e]; exact hu.mul hc
        rw [mul_comm (s j),← mul_assoc,hf hc' (hs _)]
        exact (ih.run hc' (Tint.mon.mul h P')).mul (T j) Q'
      rw [hg,eq,mul_add,map_add]
      exact ((part _ _ (ha i) (R (true,i))).add (part _ _ (hb i) (R (false,i)))).mono
        (le_of_eq (by rw [Nat.cast_succ,add_smul,one_smul]; unfold p; abel))

namespace Prism
variable {k : ℕ}

/-- Cost of conversion (each way): linear rate plus an O(1).
The rate may be required to vanish at an adapted place. -/
structure Rates (r : Prism P k) (fee : Pole) : Prop where
  isFee : fee.IsFee
  works : ∃ q : Pole, q.IsFee ∧ ∀ᶠ F in atTop, ∀ n,
    Tints (r.send n) (k*n) F ((n : ℝ) • fee + q) ∧ Tints (r.back n) n F ((n : ℝ) • fee + q)

lemma rates_native (h : P.IsFull) : (native h).Rates 0 := by
  refine ⟨.zero, 0, .zero, Eventually.of_forall fun F n => ?_⟩
  rw [smul_zero,add_zero]
  exact ⟨fun _ => Tint.mon,fun _ => Tint.mon⟩

lemma rates (r : Prism P k) {v : AbsPlace} (hv : ¬v.IsArch) (hb : P.Bezout v)
    (hs : P.Primitive v k r.S) (ht : P.Primitive v k r.T)
    (sep : P.SeparateRed v r.S.zeros.support r.T.zeros.support) :
    ∃ fee, r.Rates fee ∧ fee (.inl v) = 0 := by
  obtain ⟨d,hd,H⟩ := ((eventually_ge_atTop k).and (hb _ _ _ hs ht sep)).exists
  obtain ⟨p,q,hp,hq,pz,ep⟩ :=
    rec_cost r.pos hd hv r.send
      (fun _ _ _ h h' => r.send_mul h (by simpa))
      (fun i => if i then r.T else r.S)
      (fun i => by split; exact r.at_T; exact r.at_S)
      (fun i => by
        split
        · rw [T,r.send_back r.Q.pure_uY]; exact r.Q.whole_uMon _ _
        · rw [S,r.send_back r.Q.pure_uX]; exact r.Q.whole_uMon _ _)
      (fun i => H _ (by
        have := P.pure_uMon (keyMon P d i)
        cases i <;> simpa [keyMon,P.weight_shift]) (P.whole_uMon _ _))
  obtain ⟨p',q',hp',hq',pz',ep'⟩ :=
    rec_cost Nat.one_pos le_rfl hv r.back
      (fun _ _ _ h h' => r.back_mul (by simpa using h) h')
      (fun i => if i then r.Q.uY else r.Q.uX)
      (fun i => by split; exact r.Q.pure_uY; exact r.Q.pure_uX)
      (fun i => by split; exact ht.wholeAt; exact hs.wholeAt)
      (by
        intro i; cases i
        · exact ⟨1,0, by rw [mul_one,mul_zero,add_zero]; rfl, Sec.pure_one _,
            Sec.pure_zero _ _,r.Q.whole_one _,r.Q.whole_zero _⟩
        · exact ⟨0,1, by rw [mul_one,mul_zero,zero_add]; rfl, Sec.pure_zero _ _,
            Sec.pure_one _,r.Q.whole_zero _,r.Q.whole_one _⟩)
  refine ⟨_,⟨hp.add hp',_,hq.add hq',?_⟩,by simp [pz,pz']⟩
  filter_upwards [ep,ep'] with F e e'
  intro n
  rw [smul_add,add_add_add_comm]
  refine ⟨(e n).mono (le_add_of_nonneg_right
    (add_nonneg (smul_nonneg (Nat.cast_nonneg _) hp'.nonneg) hq'.nonneg)), ?_⟩
  specialize e' n
  rw [one_mul] at e'
  exact e'.mono (le_add_of_nonneg_left
    (add_nonneg (smul_nonneg (Nat.cast_nonneg _) hp.nonneg) hq.nonneg))

end Prism
end Pencil
end BSD.P2

end
end OAI.NumberTheory.BirchSwinnertonDyer
