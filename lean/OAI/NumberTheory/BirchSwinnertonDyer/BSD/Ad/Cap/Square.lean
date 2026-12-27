module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Cap.Chamber
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Fourier

/-! The two-label square computes the Fourier angle and shear midpoint. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad

open Flat H H.Row _root_.Filter Filter Topology
open scoped Classical


open scoped _root_.Matrix
open Long
namespace Cap

open Fan Mat CAT
variable {a : Ambient} {e : Env}
variable {A B C D : Slot} [Live A] [Live B] [Live C] [Live D]

namespace Axon

theorem perm_trans (σ : Reindex A B) (τ : Reindex B C) (x : Axon e A) :
    σ.trans τ ◂ₛ x = τ ◂ₛ σ ◂ₛ x := by
  rw [perm,Gate.perm_trans,act_trans]
  rfl

theorem perm_kron (σ : Reindex A B) (τ : Reindex C D)
    (x : Axon e A) (y : Axon e C) :
    σ.mul τ ◂ₛ (x ⊗ₛ y) = (σ ◂ₛ x) ⊗ₛ (τ ◂ₛ y) := by
  rw [perm,Gate.perm_mul,act_kron]
  rfl

end Axon

theorem square
    (s : Axon e A → Axon e A)
    (hs : ∀ x y, D2 (s x) (s y) = D2 x y) (inv : ∀ x, s (s x) = x)
    (v d p w : Axon e A)
    (sd : s d = d) (sw : s w = w)
    (r : ℝ) (hvs : D2 v (s v) = 2*r)
    (vd : D2 v d = r/2) (pd : D2 p d = 3*r/2)
    (pw : D2 p w = r/2) (pv : D2 p v = r) :
    Half p (s p) w ∧ D2 d w = r := by
  have dv := (dflip d v).trans vd
  have m : Half v (s v) d :=
    half (by linarith) (by have h := hs d v; rw [sd] at h; linarith)
  constructor
  · have vp : D2 v (s p) = D2 p (s v) := by rw [dflip,← hs p,inv]
    have q := quad p v (s v) (s p)
    rw [vp,hs,dflip v p,dflip (s p)] at q
    have k : 2*r ≤ D2 p (s p) := by linarith [m.cn p]
    have t : D2 w (s p) = D2 p w := by rw [dflip,← hs p,sw]
    exact half (by linarith) (by linarith)
  · apply Eq.trans _ pv
    apply rigid
    have h := hs w v
    rw [sw] at h
    rw [dflip d w,dflip w p,dflip d p]
    linarith [m.cn w]

open Cross Axon

section

variable [∀ i, AddCommGroup (A i)] (ha : a.Rated A) (U : Spectrum A)

def ft (ha : a.Rated A) (U : Spectrum A) (F : Fan) := (cap ha F).act U.gate

@[simp] theorem ft_wire (t) : ft ha U (wire t) = cap ha (wire t) :=
  wire_act _ _ _ U.unitary

theorem neg_ft (F) : neg A ◂ₛ ft ha U F = ft ha U F := by
  obtain ⟨τ,h⟩ := U.reindex U (neg A) (fun _ _ _ => neg_add ..)
  have g : U.gate.trans (.perm (neg A)) = (Gate.perm (e:=a.env) τ).trans U.gate :=
    Gate.ext (congrArg BasisChange.mat h)
  rw [perm,ft,← act_trans,g,act_trans,← perm,perm_cap]

theorem fixed_ft {F G H : Fan}
    (x : (cap ha F).Reads H) (y : (cap ha G).Reads H) :
    reflY A ◂ₛ (cap ha F ⊗ₛ ft ha U G) = cap ha F ⊗ₛ ft ha U G := by
  rw [reflY_eq,perm_trans,perm_kron,neg_ft,perm_cap]
  obtain ⟨d,ud,hk,hd⟩ := U.control (fun _ i => i) (XP A) (fun _ _ => rfl)
  let k := (Gate.refl (e:=a.env) A).kron U.gate
  let g : Gate a.env _ _ := ⟨d,.unitary ud⟩
  have he : k.trans (.perm (XP A)) = g.trans k := Gate.ext (congrArg BasisChange.mat hk)
  have inv := (x.ten y).diagonal g ud (by
    change ∀ i p q, p ≠ q → d.mat i p q = 0
    rw [hd]
    intro i p q hp
    exact Matrix.diagonal_apply_ne _ hp)
  have e : cap ha F ⊗ₛ ft ha U G = (cap ha F ⊗ₛ cap ha G).act k := by
    simp [ft,k,act_kron]
  rw [e,perm,← act_trans,he,act_trans,inv]

theorem turn {F G : Fan} (h : (cap ha G).Reads F) :
    D2 (cap ha F ⊗ₛ cap ha G) (reflY A ◂ₛ (cap ha F ⊗ₛ cap ha G)) =
      2 * F.sep G (a.rate A) := by
  let τ := (Reindex.swap A A).trans (XP A).symm
  have e : τ ◂ₛ (cap ha F ⊗ₛ cap ha G) = cap ha G ⊗ₛ cap ha F := by
    unfold τ; rw [perm_trans,Axon.swap]; exact h.control ha _ (fun _ _ => rfl)
  have k : (reflY A).trans τ = τ.trans (.swap A A) := by
    funext i; ext p : 1
    change (p.1-p.2,p.1-(p.1-p.2)) = (p.1-p.2,p.2)
    simp
  rw [← dPerm _ _ τ,← perm_trans,k,perm_trans τ,e,Axon.swap,
    dist_of_err ha (err_cross ha ..),sep_comm,two_mul]

variable {l u : ℝ}

def left (h : l ≤ u) := duo (by linarith : l ≤ (l+u)/2)
def right (h : l ≤ u) := duo (by linarith : (l+u)/2 ≤ u)

@[simp] theorem left_lo (h : l ≤ u) : (left h).lo = l := duo_lo _
@[simp] theorem left_hi (h : l ≤ u) : (left h).hi = (l+u)/2 := duo_hi _
@[simp] theorem right_lo (h : l ≤ u) : (right h).lo = (l+u)/2 := duo_lo _
@[simp] theorem right_hi (h : l ≤ u) : (right h).hi = u := duo_hi _

theorem square_caps (h : l ≤ u) :
    Half (cap ha (wire l) ⊗ₛ cap ha (wire u))
      (reflY A ◂ₛ (cap ha (wire l) ⊗ₛ cap ha (wire u)))
      (cap ha (left h) ⊗ₛ ft ha U (right h)) ∧
    D2 (cap ha (left h)) (ft ha U (right h)) = a.rate A/2 * (l-u)^2 := by
  rw [← dLeft (cap ha (left h))]
  refine square (fun z => reflY A ◂ₛ z) (fun _ _ => dPerm ..) (fun z => z.act_symm _)
    (cap ha (wire l) ⊗ₛ cap ha (duo h)) _ _ _ ?_ ?_ _ ?_ ?_ ?_ ?_ ?_
  · rw [ten_cap,perm_cap]
  · apply fixed_ft (H:=wire ((l+u)/2)) <;> apply Reads.cap <;> simp <;> linarith
  · rw [turn ha (.cap ha _ (by simp) (by simpa))]
    simp [sep]
  · rw [dist_of_err ha (err_polar ha ..)]
    simp [sep]; ring
  · rw [dist_of_err ha (err_polar ha ..)]
    simp [sep]; ring
  · rw [← ft_wire ha U u,← dAct _ _ ((Gate.refl A).kron U.gate.symm),
      act_kron,act_kron,ft,ft,act_symm,act_symm,act_refl,act_refl]
    have x : Center (wire l) (duo h) (left h) := by constructor <;> simp
    have y : Center (wire u) (duo h) (right h) := by constructor <;> simp [add_comm]
    rw [dist_of_err ha (err_center ha x y)]
    simp [sep]; ring
  · simp [dcap,sep,sub_sq_comm u l]

def back (F G : Fan) (r : ℝ) :=
  r/2 * ((F.lo-G.hi)^2+(F.hi-G.lo)^2)

theorem split (F G : Fan) :
    ∃ t ∈ Set.Icc (0 : ℝ) 1, (1-t)*F.lo+t*G.hi = (1-t)*F.hi+t*G.lo := by
  have hf := F.le
  have hg := G.le
  rcases hf.eq_or_lt with e|e
  · exact ⟨0,by simp,by rw [e]; ring⟩
  refine ⟨(F.hi-F.lo)/(F.hi-F.lo+(G.hi-G.lo)),?_,?_⟩
  · exact ⟨div_nonneg (by linarith) (by linarith),
      (div_le_one (by linarith)).mpr (by linarith)⟩
  · linarith [div_mul_cancel₀ (F.hi-F.lo) (show F.hi-F.lo+(G.hi-G.lo) ≠ 0 by linarith)]

theorem upper (F G : Fan) :
    D2 (cap ha F) (ft ha U G) ≤ back F G (a.rate A) := by
  set r := back F G (a.rate A)
  have hr : 0 ≤ r := by have := a.rate_nonneg A; unfold r back; positivity
  obtain ⟨t,ht,e⟩ := split F G
  let W := wire ((1-t)*F.lo+t*G.hi)
  have l : W.lo = _ := wire_lo _
  have h : W.hi = _ := (wire_hi _).trans e
  have fl : dist (cap ha F) (cap ha W) = t * Real.sqrt r := by
    rw [← sq_eq_sq₀ dist_nonneg (mul_nonneg ht.1 (Real.sqrt_nonneg r)),
      dist_cap,mul_pow,Real.sq_sqrt hr,sep,l,h]
    unfold r back; ring
  have gl : dist (cap ha W) (ft ha U G) = (1-t) * Real.sqrt r := by
    rw [← sq_eq_sq₀ dist_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) (Real.sqrt_nonneg r)),
      show cap ha W = ft ha U W from (ft_wire ..).symm,
      ft,ft,dist_act,dist_cap,mul_pow,Real.sq_sqrt hr,sep]
    have z : W.lo = W.hi := by simp [W]
    rw [z.trans h,z.symm.trans l]
    unfold r back; ring
  have k := dist_triangle (cap ha F) (cap ha W) (ft ha U G)
  rw [fl,gl] at k
  rw [D2,← Real.sq_sqrt hr,sq_le_sq₀ dist_nonneg (Real.sqrt_nonneg _)]
  linarith

theorem extend (F G : Fan) (h : F.hi-F.lo ≤ 2*(G.hi-G.lo)) :
    ∃ J, Center F J G := by
  refine ⟨duo (by linarith : 2*G.lo-F.lo ≤ 2*G.hi-F.hi),?_,?_⟩
  · rw [duo_lo]; ring
  · rw [duo_hi]; ring

theorem exact_back (F G : Fan) :
    D2 (cap ha F) (ft ha U G) = back F G (a.rate A) := by
  let u := F.hi-F.lo+(G.hi-G.lo)
  have f := F.le
  have g := G.le
  have h : 0 ≤ u := by unfold u; linarith
  let X := left h
  let Y := right h
  have k : D2 (cap ha X) (ft ha U Y) = back X Y (a.rate A) := by
    simpa [X,Y,back] using (square_caps ha U h).2
  obtain ⟨I,i⟩ := extend F X (by simp [X]; unfold u; linarith)
  obtain ⟨J,j⟩ := extend G Y (by simp [Y]; unfold u; linarith)
  have b : back F Y (a.rate A) ≤ D2 (cap ha F) (ft ha U Y) := by
    have d := (i.half ha).cn (ft ha U Y)
    rw [dflip,k,dflip _ (cap ha F),dflip _ (cap ha I),dcap] at d
    have id (r) : back X Y r = (back F Y r + back I Y r)/2 - F.sep I r/4 := by
      simp only [back,i.lo,i.hi,sep]; ring
    rw [id] at d
    linarith only [d,upper ha U I Y]
  refine (upper ha U F G).antisymm ?_
  have t : Half (ft ha U G) (ft ha U J) (ft ha U Y) := (j.half ha).act _
  have d := t.cn (cap ha F)
  rw [show D2 (ft ha U G) (ft ha U J) = _ from
    (dAct _ _ _).trans (dcap ha G J)] at d
  have id (r) : back F Y r = (back F G r + back F J r)/2 - G.sep J r/4 := by
    simp only [back,j.lo,j.hi,sep]; ring
  rw [id] at b
  linarith only [b,d,upper ha U F J]

theorem thin_sq (h : l ≤ u) :
    ∃ t, (cap ha (left h) ⊗ₛ cap ha (wire t)).Thin := by
  let x := cap ha (left h)
  let G := right h
  let m := (G.lo+G.hi)/2
  let U : Spectrum A := default
  let e := cap ha (wire l) ⊗ₛ cap ha (wire u)
  have t : e.Thin := .ten (wire_thin ..) (wire_thin ..)
  have p : (x ⊗ₛ ft ha U G).Thin :=
    t.mid (t.act _) (square_caps ha U h).1.val.eq_mid
  have q : (x ⊗ₛ cap ha G).Thin := by
    simpa [act_kron,ft] using p.act ((Gate.refl A).kron U.gate.symm)
  have r : Half (cap ha G) (ft ha U G) (cap ha (wire m)) := by
    apply half
    · rw [exact_back,dcap,sep,wire_lo,wire_hi,back]
      unfold m; exact le_of_eq (by ring)
    · rw [exact_back,exact_back,back,back,wire_lo,wire_hi]
      unfold m; exact le_of_eq (by ring)
  exact ⟨_,q.mid p (r.left x).val.eq_mid⟩

end

theorem thin_tag (ha : a.Rated A) (F : Fan) :
    ∃ t, (cap ha F ⊗ₛ cap ha (wire t)).Thin := by
  let : ∀ i, AddCommGroup (A i) := fun i => by
    letI : NeZero (Fintype.card (A i)) := ⟨(Live.pos i).ne'⟩
    exact (Fintype.equivFin _).addCommGroup
  have h : F.lo ≤ 2*F.hi-F.lo := by linarith [F.le]
  rw [cap_eq ha (F:=F) (G:=left h) (by simp) (by rw [left_hi]; ring)]
  exact thin_sq ha h

end Cap
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
