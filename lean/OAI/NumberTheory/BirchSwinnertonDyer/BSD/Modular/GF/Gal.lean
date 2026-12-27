module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.GF.Orbit
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.GF.F.Generators

/-!
# The action of Aut(ℂ)

From q-compatible generators we obtain coefficientwise Galois action
and the twisted commutation with slash.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.GF

open Auto
open scoped LaurentSeries MatrixGroups

public lemma Mer.undilate {f : Mer} {n d : ℕ} [NeZero n] {s}
    (h : f.HasQ (d*n) (dilate n s)) : f.HasQ d s := by
  have hd : 0 < d := Nat.pos_of_ne_zero (left_ne_zero_of_mul h.pos.ne')
  refine ⟨hd,?_⟩
  filter_upwards [h.reads] with z hz
  rw [reads_dilate] at hz
  convert hz using 1
  unfold qp Function.Periodic.qParam
  rw [← Complex.exp_nat_mul]
  congr 1
  have nd : (d:ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have nn : (n:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
  push_cast; field_simp

namespace F
variable (σ : ℂ ≃+* ℂ)

public lemma packets_generate (N : ℕ) [NeZero N] (K : IntermediateField ℂ F)
    (h : ∀ u : GL2 (ZMod N) → F, Weight N 0 (fun A ↦ (u A).mer) → ∀ A, u A ∈ K) :
    levelField N ≤ K := by
  exact integral_packets N K (fun u w A _ _ ↦ h u w A)

private def Partner (f g : F) :=
  ∀ ⦃d s⦄, f.mer.HasQ d s → g.mer.HasQ d (coeffMap σ s)

variable {f g f' g' : F} {d N : ℕ}


private lemma partner {s} (h : f.mer.HasQ d s) (k : g.mer.HasQ d (coeffMap σ s)) :
    Partner σ f g := by
  intro b t l
  have : NeZero d := ⟨h.pos.ne'⟩
  have : NeZero b := ⟨l.pos.ne'⟩
  have u := h.dilate b
  have v := k.dilate b
  rw [Nat.mul_comm d b] at u v
  apply Mer.undilate (n := d)
  rwa [← coeffMap_dilate,(l.dilate d).unique u,coeffMap_dilate]

private lemma const (c : ℂ) :
    Partner σ (algebraMap ℂ F c) (algebraMap ℂ F (σ c)) := by
  apply partner σ (d := 1) (s := algebraMap ℂ _ c)
  · rw [AlgHom.commutes]; exact Mer.q_const (by decide) _
  · rw [AlgHom.commutes,coeffMap_algebraMap]; exact Mer.q_const (by decide) _

public lemma exists_q (f : F) : ∃ d s, f.mer.HasQ d s :=
  let ⟨_,n,l⟩ := f.level
  ⟨_,_,l.hasQ n⟩

public lemma both (f g : F) : ∃ N : ℕ, 0 < N ∧ Level f N ∧ Level g N := by
  simpa only [level_iff] using f.modular.both g.modular

private lemma Partner.unique (h : Partner σ f g) (k : Partner σ f g') : g = g' :=
  let ⟨_,_,q⟩ := f.exists_q
  ext ((h q).ext (k q))


variable {σ} in
private lemma Partner.add (h : Partner σ f g) (k : Partner σ f' g') :
    Partner σ (f+f') (g+g') := by
  obtain ⟨N,n,a,b⟩ := both f f'
  refine partner σ (by rw [map_add]; exact (a.hasQ n).add (b.hasQ n)) ?_
  rw [map_add,map_add]
  exact (h (a.hasQ n)).add (k (b.hasQ n))

variable {σ} in
private lemma Partner.mul (h : Partner σ f g) (k : Partner σ f' g') :
    Partner σ (f*f') (g*g') := by
  obtain ⟨N,n,a,b⟩ := both f f'
  refine partner σ (by rw [map_mul]; exact (a.hasQ n).mul (b.hasQ n)) ?_
  rw [map_mul,map_mul]
  exact (h (a.hasQ n)).mul (k (b.hasQ n))

variable {σ} in
private lemma Partner.inv (h : Partner σ f g) : Partner σ f⁻¹ g⁻¹ := by
  obtain ⟨_,_,q⟩ := f.exists_q
  refine partner σ (by rw [map_inv₀]; exact q.inv) ?_
  rw [map_inv₀,map_inv₀]
  exact (h q).inv

variable (N) [NeZero N]

private structure Twin (f g : F) : Prop where
  level : g.Level N
  twist (γ δ : SL(2,ℤ)) (e : red N γ * dmat N σ = dmat N σ * red N δ) :
    Partner σ (slash (GQ.int γ) f) (slash (GQ.int δ) g)


private def total : IntermediateField ℂ F where
  carrier := {f | ∃ g, Twin σ N f g}
  add_mem' := by
    rintro _ _ ⟨_,h⟩ ⟨_,k⟩
    exact ⟨_,h.level.add k.level,fun γ δ e ↦ by
      rw [map_add,map_add]; exact (h.twist γ δ e).add (k.twist γ δ e)⟩
  mul_mem' := by
    rintro _ _ ⟨_,h⟩ ⟨_,k⟩
    exact ⟨_,h.level.mul k.level,fun γ δ e ↦ by
      rw [map_mul,map_mul]; exact (h.twist γ δ e).mul (k.twist γ δ e)⟩
  inv_mem' := by
    rintro _ ⟨_,h⟩
    exact ⟨_,h.level.inv,fun γ δ e ↦ by
      rw [map_inv₀,map_inv₀]; exact (h.twist γ δ e).inv⟩
  algebraMap_mem' c := ⟨_,level_const (σ c),fun _ _ _ ↦ by
    rw [AlgEquiv.commutes,AlgEquiv.commutes]; exact const σ _⟩

private lemma total_full : levelField N ≤ total σ N := packets_generate N _ fun u h A ↦ by
  refine ⟨_,h.level_of (A * dmat N σ),fun γ δ e ↦ ?_⟩
  rw [h.slash_of,h.slash_of,mul_assoc,← e,← mul_assoc]
  obtain ⟨_,a,b⟩ := h.q (A * red N γ) σ
  exact partner σ a b

variable {N}

private lemma Twin.partner (h : Twin σ N f g) : Partner σ f g := by
  simpa only [map_one,slash_one] using h.twist 1 1 (by simp)


private lemma complete (f : F) : ∃ g, Partner σ f g := by
  obtain ⟨M,m,l⟩ := f.level
  have : NeZero M := ⟨m.ne'⟩
  obtain ⟨_,h⟩ := total_full σ M l
  exact ⟨_,h.partner σ⟩

private def turn (f : F) := (complete σ f).choose

private lemma turn_spec (f) : Partner σ f (turn σ f) := (complete σ f).choose_spec

private lemma turn_eq (h : Partner σ f g) : turn σ f = g := (turn_spec σ f).unique σ h

private lemma turn_one (f : F) : turn 1 f = f :=
  turn_eq _ fun {_ s} q ↦ (show s = coeffMap 1 s by ext; simp) ▸ q

private lemma turn_mul (τ f) : turn (σ*τ) f = turn σ (turn τ f) :=
  turn_eq _ fun {_ _} q ↦ by rw [coeffMap_comp]; exact turn_spec _ _ (turn_spec _ _ q)

public section

def gal : F ≃+* F where
  toFun := turn σ
  invFun := turn σ⁻¹
  left_inv _ := by rw [← turn_mul,inv_mul_cancel,turn_one]
  right_inv _ := by rw [← turn_mul,mul_inv_cancel,turn_one]
  map_mul' x y := turn_eq _ ((turn_spec _ x).mul (turn_spec _ y))
  map_add' x y := turn_eq _ ((turn_spec _ x).add (turn_spec _ y))

lemma gal_one (f : F) : gal 1 f = f := turn_one f
lemma gal_mul (τ f) : gal (σ*τ) f = gal σ (gal τ f) := turn_mul σ τ f
lemma gal_symm (f) : (gal σ).symm f = gal σ⁻¹ f := by rfl

lemma gal_const (c : ℂ) : gal σ (algebraMap ℂ F c) = algebraMap ℂ F (σ c) :=
  turn_eq _ (const _ _)


lemma q_gal {s} (h : f.mer.HasQ d s) : (gal σ f).mer.HasQ d (coeffMap σ s) :=
  turn_spec _ _ h

lemma gal_eq {s} (h : f.mer.HasQ d s) (k : g.mer.HasQ d (coeffMap σ s)) :
    gal σ f = g := turn_eq _ (partner _ h k)

lemma gal_fixed_iff {s} (h : f.mer.HasQ d s) :
    gal σ f = f ↔ coeffMap σ s = s :=
  ⟨fun e ↦ (q_gal σ h).unique (by rwa [e]),fun e ↦ gal_eq σ h (by rwa [e])⟩

private lemma twin (l : f.Level N) : Twin σ N f (gal σ f) := by
  obtain ⟨g,h⟩ := total_full σ N l
  have e : gal σ f = g := turn_eq _ (h.partner σ)
  rwa [e]

lemma Level.gal (l : f.Level N) : (F.gal σ f).Level N := (twin σ l).level

lemma gal_slash (l : f.Level N) {γ δ}
    (e : red N γ * dmat N σ = dmat N σ * red N δ) :
    gal σ (slash (GQ.int γ) f) = slash (GQ.int δ) (gal σ f) :=
  turn_eq _ ((twin σ l).twist γ δ e)

lemma gal_j : gal σ j = j := (gal_fixed_iff σ q_j).mpr (good_j.fixed _)

lemma period_gal (p : f.mer.Period d) (n : 0 < d) : (gal σ f).mer.Period d :=
  (q_gal σ (qexp_spec n p)).period


lemma qexp_gal (n : 0 < d) (p : f.mer.Period d) :
    qexp d (gal σ f) = coeffMap σ (qexp d f) := qexp_eq (q_gal σ (qexp_spec n p))

lemma gal_diag (a b : ℚ) (p : 0 < a*b) (f : F) :
    gal σ (slash (GQ.diag a b p) f) = slash (GQ.diag a b p) (gal σ f) := by
  let r := a/b
  have rn := Rat.num_pos.mpr (show 0 < r by rw [show r=a/b from rfl,div_pos_iff]; exact mul_pos_iff.mp p)
  obtain ⟨d,s,h⟩ := f.exists_q
  have e : 0 < d*r.den := Nat.mul_pos h.pos r.den_pos
  have k : ((d*r.den:ℕ):ℚ) * (a/b) = d * r.num.toNat := by
    rw [Nat.cast_mul,mul_assoc]
    congr 1
    have den : (r.den : ℚ) ≠ 0 := by exact_mod_cast r.den_pos.ne'
    have ed := (div_eq_iff den).mp r.num_div_den
    exact (mul_comm ..).trans (ed.symm.trans (by exact_mod_cast (Int.toNat_of_nonneg rn.le).symm))
  have : NeZero r.num.toNat := ⟨by omega⟩
  apply gal_eq σ (by rw [mer_slash]; exact h.diag _ _ p e _ k)
  rw [mer_slash,coeffMap_dilate]
  exact (q_gal σ h).diag _ _ p e _ k

end
end F


public section
namespace Weight

variable {N : ℕ} [NeZero N] {u : GL2 (ZMod N) → F}

lemma gal_of (h : Weight N 0 (fun A ↦ (u A).mer)) (A σ) :
    F.gal σ (u A) = u (A * dmat N σ) :=
  let ⟨_,a,b⟩ := h.q A σ
  F.gal_eq σ a b

lemma gal_toF {v} (h : Weight N 0 v) (A σ) :
    F.gal σ (h.toF A) = h.toF (A * dmat N σ) :=
  gal_of (h.congr' (fun _ ↦ (h.mer_toF _).symm)) A σ

lemma of_covariant (s : ∀ A γ, F.slash (GQ.int γ) (u A) = u (A * red N γ))
    (g : ∀ A σ, F.gal σ (u A) = u (A * dmat N σ)) :
    Weight N 0 (fun A ↦ (u A).mer) where
  slash A γ := by rw [← F.mer_slash,s,zpow_zero,one_mul]
  q A σ := by
    have l : (u A).Level N := fun γ h ↦ by rw [s,(mem_gamma _).mp h,mul_one]
    have t := l.hasQ (NeZero.pos _)
    exact ⟨_,t,by rw [← g]; exact F.q_gal _ t⟩


variable {k : ℤ} {f g : GL2 (ZMod N) → Mer} {A : GL2 (ZMod N)}

lemma all_zero (h : Weight N k f) (e : f A = 0) (B) : f B = 0 := by
  obtain ⟨γ,σ,r⟩ := exists_red_dmat N (A⁻¹ * B)
  have j : A * red N γ * dmat N σ = B := by rw [mul_assoc,r,mul_inv_cancel_left]
  have t := h.slash A γ
  rw [e,map_zero] at t
  have z := (mul_eq_zero.mp t.symm).resolve_left (zpow_ne_zero _ (den_ne _))
  obtain ⟨_,a,b⟩ := h.q (A * red N γ) σ
  rw [← j,b.zero_iff,a.zero_iff.mp z,map_zero]

lemma coincide (h : Weight N k f) (r : Weight N k g) (e : f A = g A) (B) :
    f B = g B := sub_eq_zero.mp ((h.sub r).all_zero (sub_eq_zero.mpr e) B)

end Weight
end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.GF
