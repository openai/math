module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Cap.Square
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Cloud.Bridge

/-! Transfer wide-gauge results to the cloud via tagged niceness. Axons track warm atoms, and Shadow relates admitted ones to cloud points without metric change. -/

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

/-- Same point (via an admitted atom). -/
def Shadow (x : Axon e A) (X : Core e A) : Prop :=
  ∃ p, x.Rep p ∧ p.Admitted ∧ Cloud.ofProg p = X.val

section
variable {x x' x'' : Axon e A} {y : Axon e B}
variable {X X' X'' : Core e A} {Y : Core e B}

theorem Shadow.dist (h : Shadow x X) (g : Shadow x' X') : dist X X' = dist x x' := by
  obtain ⟨_,i,r,s⟩ := h
  obtain ⟨_,j,u,t⟩ := g
  rw [← Core.dist_val,← s,← t,Cloud.dist_ofProg r u,i.dist j]

theorem Shadow.eq (h : Shadow x X) (g : Shadow x' X') (e : x = x') : X = X' := by
  rw [← dist_eq_zero,h.dist g,e,dist_self]

theorem Shadow.mid (h : Shadow x X) (g : Shadow x' X') (k : Shadow x'' X'')
    (e : Half x x' x'') : mid X X' = X'' := by
  refine .symm (Half.eq_mid ?_)
  rw [Half,IsMix,h.dist g,h.dist k,k.dist g]
  exact e

theorem Shadow.ten (h : Shadow x X) (g : Shadow y Y) :
    Shadow (x ⊗ₛ y) (X ⊗ₛ Y) := by
  obtain ⟨_,i,r,s⟩ := h
  obtain ⟨_,j,u,t⟩ := g
  exact ⟨_,i.ten j,r.ten u,by rw [Cloud.ofProg_ten r u,s,t,Core.val_ten]⟩

theorem Shadow.act (h : Shadow x X) (g : Gate e A B) (hg : g.change.Unitary) :
    Shadow (x.act g) (X.act g) := by
  obtain ⟨_,i,r,s⟩ := h
  exact ⟨_,i.act _,r.change g.ready,
    by rw [Core.val_act_unitary g hg,← s,← Cloud.ofProg_act r g.ready]; rfl⟩

theorem Shadow.perm (h : Shadow x X) (σ : Reindex A B) :
    Shadow (σ ◂ₛ x) (σ ◂ₛ X) := h.act _ (.perm σ)

end

variable (ha : a.Rated A)
include ha

theorem admitted (F) : (play a A F).Admitted := by
  obtain ⟨t,h⟩ := thin_tag ha F
  have k := h.of_rep ((rep_cap ha F).ten (rep_cap ha (wire t)))
  rw [Shape.own_mul,play_wire] at k
  have tag : (play a A F).Tagged A.own :=
    ⟨pp ..,A,inferInstance,_,a.portal_qGen A t,k⟩
  exact ⟨warm ha F,tag.nice (.gen _)⟩

theorem base_shadow (l u) :
    Cloud.ofProg (play a A (.pair l u)) = (a.ghz A l u).val := by
  have hv : H2.vol (Cloud.ofProg (play a A (.pair l u))) = 0 := by
    rw [← a.env.cash_inj,Cloud.vol_ofProg (admitted ha _),v_zero,map_zero]
  rw [Ambient.ghz,_root_.ite_eq_left ha,Cloud.val_core,← play,hv,neg_zero,H2.shift_zero]

theorem sh (l u) : Shadow (cap ha (.pair l u)) (a.ghz A l u) :=
  ⟨_,rep_cap ..,admitted ha _,base_shadow ha l u⟩

theorem sh_wire (t) : Shadow (cap ha (wire t)) (a.q A t) := by
  rw [cap_eq ha (F:=wire t) (G:=.pair t t) (by simp) (by simp)]
  exact sh ha _ _

omit ha in
theorem tap_shadow {x : Core a.env A} {l u} (h : x.Taps l u) (F : Fan)
    (hf : l ≤ F.lo) (hg : F.hi ≤ u) :
    ∃ y, Shadow y x ∧ y.Reads F := by
  induction h with
  | ghz r o =>
    exact ⟨_,sh r _ _,.cap r (duo o) (by simpa) (by simpa)⟩
  | ten _ _ ih jh =>
    obtain ⟨_,i,h⟩ := ih hf hg
    obtain ⟨_,j,g⟩ := jh hf hg
    exact ⟨_,i.ten j,h.ten g⟩
  | perm _ σ ih =>
    obtain ⟨_,i,h⟩ := ih hf hg
    exact ⟨_,i.perm σ,h.perm σ⟩
  | sub _ l _ r ih => exact ih (l.trans hf) (hg.trans r)

omit ha [Live A] in
theorem unrated (hn : ¬ a.Rated A) : a.rate A = 0 := by
  unfold Place.Rated at hn
  rw [Place.rate,Place.Z.std,_root_.dite_eq_right hn]

omit ha in
theorem ghz_unrated (hn : ¬ a.Rated A) (l u) : a.ghz A l u = 0 := by
  rw [Ambient.ghz,_root_.ite_eq_right hn]

omit ha in
theorem core_act_zero (g : Gate e A A) (hg : g.change.Unitary) :
    (0 : Core e A).act g = 0 :=
  Core.ext (by rw [Core.val_act_unitary g hg,Core.val_zero,Cloud.act_zero hg])

variable [∀ i, AddCommGroup (A i)]

omit ha in
theorem plane_unrated (hn : ¬ a.Rated A) (l u) : a.plane A l u = 0 := by
  unfold Ambient.plane
  rw [ghz_unrated hn,ghz_unrated hn,core_act_zero _ (Spectrum.unitary _),ite_self]

theorem sp {l u} (h : l ≤ u) :
    Shadow (cap ha (duo h)) (a.plane A l u) := by
  rw [Ambient.plane,_root_.ite_eq_left h]
  exact sh ha l u

theorem sn {l u} (h : l ≤ u) :
    Shadow (ft ha default (duo h)) (a.plane A u l) := by
  rcases h.eq_or_lt with rfl|k
  · unfold ft
    rw [cap_eq ha (F:=duo h) (G:=wire l) (by simp) (by simp),
      wire_act ha _ _ (Spectrum.unitary _)]
    rw [Ambient.plane,_root_.ite_eq_left h]
    exact sh_wire ha l
  rw [Ambient.plane,_root_.ite_eq_right k.not_ge]
  exact (sh ha l u).act _ (Spectrum.unitary _)

end Cap

open Cap Fan

section

open CAT
variable {A B : Slot} [Live A] [Live B] {l u r s : ℝ}

namespace Ambient

variable (a : Ambient)

theorem impl_admitted_ghzGen (h : a.Rated A) (F : Fan) :
    (a.env.gen (a.ghzGen A F)).Admitted := admitted h F

theorem impl_ofProg_ghzGen (h : a.Rated A) (F : Fan) :
    Cloud.ofProg (a.env.gen (a.ghzGen A F)) = (a.ghz A F.lo F.hi).val := by
  rw [← play,← base_shadow h,← dist_eq_zero,Cloud.dist_ofProg (admitted h _) (admitted h _),
    (rep_cap h _).dist (rep_cap h _)]
  rw [dist_eq_zero]
  exact cap_eq h (duo_lo F.le).symm (duo_hi F.le).symm

theorem impl_admitted_qGen (h : a.Rated A) (t : ℝ) :
    (a.env.gen (a.qGen A t)).Admitted := by
  rw [← play_wire]; exact admitted h _

theorem impl_ofProg_qGen (h : a.Rated A) (t : ℝ) :
    Cloud.ofProg (a.env.gen (a.qGen A t)) = (a.q A t).val := by
  rw [← play_wire,play,impl_ofProg_ghzGen a h,wire_lo,wire_hi,ghz_self]

/-- Closed half-plane metric. -/
theorem impl_dist_ghz_sq (A : Slot) [Live A] (h : l ≤ u) (k : r ≤ s) :
    dist (a.ghz A l u) (a.ghz A r s) ^ 2 =
      a.rate A / 2 * ((l - r) ^ 2 + (u - s) ^ 2) := by
  by_cases g : a.Rated A
  · rw [(sh g _ _).dist (sh g _ _),dist_cap]
    simp [sep,min_eq_left h,min_eq_left k,max_eq_right h,max_eq_right k]
  simp [ghz_unrated g, unrated g]

theorem impl_perm_ghz (σ : Reindex A B) (l u : ℝ) :
    σ ◂ₛ (a.ghz A l u) = a.ghz B l u := by
  by_cases g : a.Rated A
  · exact ((sh g l u).perm σ).eq (sh (g.perm σ) l u) (perm_cap ..)
  have f : ¬ a.Rated B := fun k => g (k.perm σ.symm)
  rw [ghz_unrated g,ghz_unrated f,Core.perm_zero]

theorem impl_ten_ghz (h : a.Rated A) (k : a.Rated B) (l u : ℝ) :
    a.ghz A l u ⊗ₛ a.ghz B l u = a.ghz (A * B) l u := by
  exact ((sh h l u).ten (sh k l u)).eq (sh (h.mul k) l u) (ten_cap ..)

theorem impl_unitary_q (g : Gate a.env A A) (hg : g.change.Unitary) (t : ℝ) :
    (a.q A t).act g = a.q A t := by
  by_cases f : a.Rated A
  · exact ((sh_wire f t).act g hg).eq (sh_wire f t) (wire_act f t g hg)
  rw [q,ghz_unrated f,core_act_zero _ hg]

end Ambient

namespace Core.Taps

variable {a : Ambient} {x : Core a.env A}

/-- Any diagonal phase on the label preserves the template product. -/
theorem impl_diagonal (h : x.Taps l u)
    (g : Gate a.env A A) (hg : g.change.Unitary)
    (hd : ∀ i a b, a ≠ b → g.mat i a b = 0) :
    x.act g = x := by
  obtain ⟨_,i,r⟩ := tap_shadow h (duo h.le) (by simp) (by simp)
  exact (i.act g hg).eq i (r.diagonal g hg hd)

/-- Use tapped labels to control permutations of target template. -/
theorem impl_control (h : x.Taps l u) (hb : a.Rated B)
    (σ : Reindex (A * B) (A * B)) (hσ : ∀ i p, (σ i p).1 = p.1) :
    σ ◂ₛ (x ⊗ₛ a.ghz B l u) = x ⊗ₛ a.ghz B l u := by
  obtain ⟨_,i,r⟩ := tap_shadow h (duo h.le) (by simp) (by simp)
  have j := i.ten (sh hb l u)
  exact (j.perm σ).eq j (r.control hb σ hσ)

/-- Use tapped labels to control unitaries of target wire. -/
theorem impl_wire (h : x.Taps l l) (hb : a.Rated B)
    (g : Gate a.env (A * B) (A * B)) (hg : g.change.Unitary)
    (hc : ∀ i (p q : (A * B) i), p.1 ≠ q.1 → g.mat i p q = 0) :
    (x ⊗ₛ a.q B l).act g = x ⊗ₛ a.q B l := by
  obtain ⟨_,i,r⟩ := tap_shadow h (wire l) (by simp) (by simp)
  have j := i.ten (sh_wire hb l)
  exact (j.act g hg).eq j (r.control_wire hb g hg hc)

end Core.Taps

end

section

open CAT Cross

variable {A B : Slot} [Live A] [Live B] {l u : ℝ}

namespace Ambient

variable (a : Ambient) [∀ i, AddCommGroup (A i)]

variable (A)

theorem impl_dist_plane_sq (l u r s : ℝ) :
    dist (a.plane A l u) (a.plane A r s) ^ 2 =
      a.rate A / 2 * ((l-r)^2 + (u-s)^2) := by
  by_cases g : a.Rated A
  · rcases le_total l u with h|h <;> rcases le_total r s with k|k
    · rw [(sp g h).dist (sp g k),dist_cap]
      simp [sep]
    · rw [(sp g h).dist (sn g k),← D2,exact_back]
      simp [back]
    · rw [dist_comm,(sp g k).dist (sn g h),← D2,exact_back]
      simp [back, sub_sq_comm l, sub_sq_comm u]
    · rw [(sn g h).dist (sn g k),ft,ft,Axon.dist_act,dist_cap]
      simp [sep,add_comm]
  simp [plane_unrated g,unrated g]

/-- Shear midpoint. -/
theorem impl_mid_reflY (h : l ≤ u) :
    mid (a.q A l ⊗ₛ a.q A u) (reflY A ◂ₛ (a.q A l ⊗ₛ a.q A u)) =
      a.ghz A l ((l+u)/2) ⊗ₛ a.plane A u ((l+u)/2) := by
  by_cases g : a.Rated A
  · have t := (sh_wire g l).ten (sh_wire g u)
    exact t.mid (t.perm _) ((sh g _ _).ten (sn g (by linarith))) (square_caps g default h).1
  simp [-ghz_self,q,ghz_unrated g,plane_unrated g]

end Ambient

end

section

namespace Ambient

open H2 ProbabilityTheory

variable (a : Ambient)

theorem impl_disp_ghz (A : Slot) [Live A] (l u r s : ℝ) :
    disp (a.ghz A l u).val (a.ghz A r s).val =
      gaussianReal 0 (dist (a.ghz A l u) (a.ghz A r s) ^ 2).toNNReal := by
  by_cases g : a.Rated A
  · rw [(sh g l u).dist (sh g r s),dist_cap,← normal]
    apply disp_eq_normal
    intro t
    rw [← base_shadow g,← base_shadow g,← a.env.cash_inj,
      Cloud.call_ofProg (admitted g _) (admitted g _),fee_play g,call_play g]
    rfl
  rw [ghz_unrated g,ghz_unrated g,dist_self,zero_pow (by decide),← normal]
  apply disp_eq_normal
  intro t
  rw [target_zero]
  rcases le_total 0 t with h|h
  · rw [gap_of_le (le_shift_self h _),posPart_of_nonpos (neg_nonpos.mpr h)]
  · rw [gap_of_ge (shift_le_self h _),posPart_of_nonneg (neg_nonneg.mpr h),
      vol_shift,Cloud.mass_eq]
    ring

end Ambient

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
