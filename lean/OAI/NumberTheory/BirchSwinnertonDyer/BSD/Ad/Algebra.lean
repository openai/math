module
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Near
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Carries

/-!
# Biproducts and tensor algebra via carry
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad

open H.Row Mat H2

variable {A B C D : Slot} [Live A] [Live B] [Live C] [Live D] {e : Env}

namespace Cloud

namespace Carry

variable (h : e.Peers A B) (X : Cloud e A) (Y : Cloud e B)
include h

theorem inl : X.Carry (inl A B ℂ) (X.sum Y) := (carry_sum h ..).1
theorem inr : Y.Carry (inr A B ℂ) (X.sum Y) := (carry_sum h ..).2.1
theorem fst : (X.sum Y).Carry (fst A B ℂ) X := (carry_sum h ..).2.2.1
theorem snd : (X.sum Y).Carry (snd A B ℂ) Y := (carry_sum h ..).2.2.2

end Carry

variable {X X' : Cloud e A} {Y Y' : Cloud e B} {Z : Cloud e C} {W : Cloud e D}

theorem carry_from_sum (h : e.Peers A B) {f} :
    (X.sum Y).Carry f Z ↔ X.Carry (f ◆ inl A B ℂ) Z ∧ Y.Carry (f ◆ inr A B ℂ) Z := by
  constructor
  · exact fun hf => ⟨(Carry.inl h ..).mm hf, (Carry.inr h ..).mm hf⟩
  · rintro ⟨hf, hg⟩
    have hh := ((Carry.fst h X Y).mm hf).add ((Carry.snd h X Y).mm hg)
    rwa [mm_assoc, mm_assoc, ← mm_add, sum_proj, mm_one] at hh

theorem carry_to_sum (h : e.Peers A B) {f} :
    Z.Carry f (X.sum Y) ↔ Z.Carry (fst A B ℂ ◆ f) X ∧ Z.Carry (snd A B ℂ ◆ f) Y := by
  constructor
  · exact fun hf => ⟨hf.mm (Carry.fst h ..), hf.mm (Carry.snd h ..)⟩
  · rintro ⟨hf, hg⟩
    have hh := (hf.mm (Carry.inl h X Y)).add (hg.mm (Carry.inr h X Y))
    rwa [← mm_assoc, ← mm_assoc (inr A B ℂ), ← add_mm, sum_proj, one_mm] at hh

theorem carry_cols (h : e.Peers A B) {f g} :
    (X.sum Y).Carry (cols f g) Z ↔ X.Carry f Z ∧ Y.Carry g Z := by
  rw [carry_from_sum h, cols_inl, cols_inr]

theorem carry_rows (h : e.Peers A B) {f g} :
    Z.Carry (rows f g) (X.sum Y) ↔ Z.Carry f X ∧ Z.Carry g Y := by
  rw [carry_to_sum h, fst_rows, snd_rows]

theorem carry_bidi (h : e.Peers A B) (k : e.Peers C D) {f g} :
    (X.sum Y).Carry (bidi f g) (Z.sum W) ↔ X.Carry f Z ∧ Y.Carry g W := by
  rw [carry_from_sum h, bidi_inl, bidi_inr]
  constructor
  · rintro ⟨hf, hg⟩
    constructor
    · simpa using hf.mm (Carry.fst k ..)
    · simpa using hg.mm (Carry.snd k ..)
  · rintro ⟨hf, hg⟩
    exact ⟨hf.mm (.inl k ..), hg.mm (.inr k ..)⟩

theorem sum_le (h : e.Peers A B) : X.sum Y ≤ X'.sum Y' ↔ X ≤ X' ∧ Y ≤ Y' := by
  rw [← carry_one, ← bidi_one (A:=A) (B:=B), carry_bidi h h, carry_one, carry_one]

theorem sum_eq_of_maps (h : e.Peers A B) {W : Cloud e (A + B)}
    (i : X.Carry (inl A B ℂ) W) (j : Y.Carry (inr A B ℂ) W)
    (p : W.Carry (fst A B ℂ) X) (q : W.Carry (snd A B ℂ) Y) : X.sum Y = W := by
  apply le_antisymm
  · rw [← carry_one, carry_from_sum h, one_mm, one_mm]; exact ⟨i, j⟩
  · rw [← carry_one, carry_to_sum h, mm_one, mm_one]; exact ⟨p, q⟩

theorem Matches.bidi (h : e.Peers A B) (k : e.Peers C D)
    {u v} (hf : X.Matches u Z) (hg : Y.Matches v W) :
    (X.sum Y).Matches (u.bidi v) (Z.sum W) :=
  ⟨(carry_bidi h k).mpr ⟨hf.fwd, hg.fwd⟩, (carry_bidi k h).mpr ⟨hf.bwd, hg.bwd⟩⟩

theorem act_bidi (h : e.Peers A B) (k : e.Peers C D)
    {u : BasisChange C A} {v : BasisChange D B} (hu : e.Ready u) (hv : e.Ready v)
    (X : Cloud e A) (Y : Cloud e B) :
    act (u.bidi v) (X.sum Y) = (act u X).sum (act v Y) :=
  (Matches.bidi h k (.act hu X) (.act hv Y)).act_eq

theorem sum_shift (h : e.Peers A B) (s) (X : Cloud e A) (Y : Cloud e B) :
    (shift s X).sum (shift s Y) = shift s (X.sum Y) :=
  sum_eq_of_maps h ((Carry.inl h ..).shift _) ((Carry.inr h ..).shift _)
    ((Carry.fst h ..).shift _) ((Carry.snd h ..).shift _)

theorem Carry.free {f : Op B A} (h : e.Peers A B) (hf : e.Cost f 0) :
    Carry (e:=e) 0 f 0 := by simpa using Carry.cost h hf

theorem sum_zero (h : e.Peers A B) :
    (0 : Cloud e A).sum (0 : Cloud e B) = 0 :=
  sum_eq_of_maps h (.free h.left .inl) (.free h.right .inr)
    (.free h.left.symm .fst) (.free h.right.symm .snd)

theorem sum_sup (h : e.Peers A B) :
    (X ⊔ X').sum (Y ⊔ Y') = X.sum Y ⊔ X'.sum Y' := by
  apply eq_of_forall_ge_iff
  intro V
  rw [← carry_one, ← carry_one (X:=_ ⊔ _), carry_sup]
  simp only [carry_from_sum h, carry_sup]
  tauto

theorem sum_inf (h : e.Peers A B) :
    (X ⊓ X').sum (Y ⊓ Y') = X.sum Y ⊓ X'.sum Y' := by
  apply eq_of_forall_le_iff
  intro V
  rw [← carry_one, ← carry_one (X':=_ ⊓ _), carry_inf]
  simp only [carry_to_sum h, carry_inf]
  tauto

/-- Naturality of extension. -/
theorem extend_map {a : Op B A} {b : Op D C} (ha : e.Admits a) (hb : e.Admits b)
    {i j} (hi : X.Carry i Z) (hj : Y.Carry j W) (comm : j ◆ a = b ◆ i) :
    (X.extend a Y).Carry j (Z.extend b W) := by
  rw [carry_extend ha, comm]
  exact ⟨hi.mm (.extend hb ..), hj.mono le_rfl (le_extend hb ..)⟩

theorem cut_map {a : Op B A} {b : Op D C} (ha : e.Admits a) (hb : e.Admits b)
    {i j} (hi : X.Carry i Z) (hj : Y.Carry j W) (comm : j ◆ a = b ◆ i) :
    (X.cut a Y).Carry i (Z.cut b W) := by
  rw [carry_cut hb, ← comm]
  exact ⟨hi.mono (cut_le ha ..) le_rfl, (Carry.cut ha ..).mm hj⟩

end Cloud
open Cloud

namespace Env.Admits

theorem inl (h : e.Peers A B) : e.Admits (inl A B ℂ) := (Carry.inl h 0 0).admits
theorem inr (h : e.Peers A B) : e.Admits (inr A B ℂ) := (Carry.inr h 0 0).admits
theorem fst (h : e.Peers A B) : e.Admits (fst A B ℂ) := (Carry.fst h 0 0).admits
theorem snd (h : e.Peers A B) : e.Admits (snd A B ℂ) := (Carry.snd h 0 0).admits

theorem cols {f : Op C A} {g : Op C B} (hf : e.Admits f) (hg : e.Admits g) :
    e.Admits (cols f g) := by
  have h := hf.peers.trans hg.peers.symm
  rw [cols_eq]
  exact (hf.mm (.fst h)).add (hg.mm (.snd h))

theorem rows {f : Op A C} {g : Op B C} (hf : e.Admits f) (hg : e.Admits g) :
    e.Admits (rows f g) := by
  have h := hf.peers.symm.trans hg.peers
  rw [rows_eq]
  exact ((inl h).mm hf).add ((inr h).mm hg)

theorem bidi (h : e.Peers A B)
    {f : Op C A} {g : Op D B} (hf : e.Admits f) (hg : e.Admits g) :
    e.Admits (bidi f g) :=
  (hf.cols (.zero (h.symm.trans hf.peers))).rows (.cols (.zero (h.trans hg.peers)) hg)

end Env.Admits

namespace Cloud

section
variable (h : e.Peers A B) (k : e.Peers C D)
  {a : Op C A} {b : Op D B} (ha : e.Admits a) (hb : e.Admits b)
  (X : Cloud e A) (Y : Cloud e B) (Z : Cloud e C) (W : Cloud e D)
include h k ha hb

theorem extend_bidi :
    (X.sum Y).extend (a.bidi b) (Z.sum W) = (X.extend a Z).sum (Y.extend b W) := by
  have g := ha.bidi h hb
  refine Eq.symm (sum_eq_of_maps k ?_ ?_ ?_ ?_)
  · exact extend_map ha g (.inl h ..) (.inl k ..) (by simp)
  · exact extend_map hb g (.inr h ..) (.inr k ..) (by simp)
  · exact extend_map g ha (.fst h ..) (.fst k ..) (by simp)
  · exact extend_map g hb (.snd h ..) (.snd k ..) (by simp)

theorem cut_bidi :
    (X.sum Y).cut (a.bidi b) (Z.sum W) = (X.cut a Z).sum (Y.cut b W) := by
  have g := ha.bidi h hb
  refine Eq.symm (sum_eq_of_maps h ?_ ?_ ?_ ?_)
  · exact cut_map ha g (.inl h ..) (.inl k ..) (by simp)
  · exact cut_map hb g (.inr h ..) (.inr k ..) (by simp)
  · exact cut_map g ha (.fst h ..) (.fst k ..) (by simp)
  · exact cut_map g hb (.snd h ..) (.snd k ..) (by simp)
end

variable {X X' : Cloud e A} {Y Y' : Cloud e B} {Z : Cloud e C} {W : Cloud e D}

theorem ten_mono (hX : X ≤ X') (hY : Y ≤ Y') : X.ten Y ≤ X'.ten Y' := by
  have := (Carry.of_le hX).kron (.of_le hY)
  rwa [kron_one, carry_one] at this

theorem leak_ten {f : Op B A} (hf : e.Admits f)
    (X : Cloud e A) (Y : Cloud e B) (Z : Cloud e C) :
    (X.ten Z).leak (f ⍟ (1 : Op C C)) (Y.ten Z) = X.leak f Y := by
  rw [leak_cut hf, leak_cut (hf.kron .one), ← cut_ten hf]
  simp [hf.peers.ratio_mul_right]

theorem extend_ten {f : Op B A} (hf : e.Admits f)
    (X : Cloud e A) (Y : Cloud e B) (Z : Cloud e C) :
    (X.extend f Y).ten Z = (X.ten Z).extend (f ⍟ (1 : Op C C)) (Y.ten Z) := by
  have hle : (X.ten Z).extend (f ⍟ (1 : Op C C)) (Y.ten Z) ≤ (X.extend f Y).ten Z :=
    (extend_le (hf.kron .one)).mpr
      ⟨(Carry.extend hf ..).kron .one, ten_mono (le_extend hf ..) le_rfl⟩
  by_contra h
  have g := vol_strictMono (lt_of_le_of_ne hle (Ne.symm h))
  rw [vol_ten] at g
  have k := leak_ten hf X Y Z
  rw [leak, leak, vol_ten] at k
  linarith only [g, k]

theorem ten_cut {f : Op B A} (hf : e.Admits f)
    (X : Cloud e A) (Y : Cloud e B) (Z : Cloud e C) :
    Z.ten (X.cut f Y) = (Z.ten X).cut ((1 : Op C C) ⍟ f) (Z.ten Y) := by
  have h := ((Matches.perm (.swap A C) (X.ten Z)).cut
    (Matches.perm (.swap B C) (Y.ten Z)) (hf.kron .one) (Reindex.swap_nat ..)).act_eq
  rw [ten_swap, ten_swap, ← cut_ten hf] at h
  rw [← h]
  exact (ten_swap ..).symm

theorem ten_extend {f : Op B A} (hf : e.Admits f)
    (X : Cloud e A) (Y : Cloud e B) (Z : Cloud e C) :
    Z.ten (X.extend f Y) = (Z.ten X).extend ((1 : Op C C) ⍟ f) (Z.ten Y) := by
  have h := ((Matches.perm (.swap A C) (X.ten Z)).extend
    (Matches.perm (.swap B C) (Y.ten Z)) (hf.kron .one) (Reindex.swap_nat ..)).act_eq
  rw [ten_swap, ten_swap, ← extend_ten hf] at h
  rw [← h]
  exact (ten_swap ..).symm

theorem sup_ten : (X ⊔ X').ten Y = X.ten Y ⊔ X'.ten Y := by
  rw [← extend_one, extend_ten .one, kron_one, extend_one]

theorem ten_sup : X.ten (Y ⊔ Y') = X.ten Y ⊔ X.ten Y' := by
  rw [← extend_one, ten_extend .one, kron_one, extend_one]

theorem inf_ten : (X ⊓ X').ten Y = X.ten Y ⊓ X'.ten Y := by
  rw [← cut_one, cut_ten .one, kron_one, cut_one]

theorem ten_inf : X.ten (Y ⊓ Y') = X.ten Y ⊓ X.ten Y' := by
  rw [← cut_one, ten_cut .one, kron_one, cut_one]

@[simp] theorem shift_ten (s) : (shift s X).ten Y = shift s (X.ten Y) := by
  have h := ((Matches.lift s X).kron (.refl Y)).act_eq
  have g : (e.lift A s).kron (.refl B) = e.lift _ s := by apply BasisChange.ext; simp
  rw [← h, g, act_lift]

@[simp] theorem ten_shift (s) : X.ten (shift s Y) = shift s (X.ten Y) := by
  have h := ((Matches.refl X).kron (.lift s Y)).act_eq
  have g : (BasisChange.refl A).kron (e.lift B s) = e.lift _ s := by apply BasisChange.ext; simp
  rw [← h, g, act_lift]

theorem perm_mul (s : Reindex A C) (t : Reindex B D) (X : Cloud e A) (Y : Cloud e B) :
    perm (s.mul t) (X.ten Y) = (perm s X).ten (perm t Y) := by
  have h : (BasisChange.perm s).kron (.perm t) = .perm (s.mul t) := by
    apply BasisChange.ext; simp
  rw [perm, ← h, act_kron (.perm _) (.perm _)]
  rfl

theorem ten_unitR (X : Cloud e A) : perm (.unitR A) (X.ten (0 : Cloud e 1)) = X := by
  have h : Reindex.unitR A = (Reindex.swap A 1).trans (.unitL A) := by
    funext;ext; rfl
  rw [h, perm_trans, ten_swap, ten_unitL]

/-- Any scalar action of bounded log cost carries up to the same shift
(on EVERY cloud point, not just origin). -/
theorem Carry.scalar {r : ℕ → ℂ} {s} (h : e.Pays (fun i => ‖r i‖) s)
    (X : Cloud e A) : X.Carry (r • (1 : Op A A)) (H2.shift s X) := by
  have k : e.Cost (r • (1 : Op 1 1)) s := by simpa using (Place.Cost.one (A:=1)).smul h
  let Y := X.ten (0 : Cloud e 1)
  have m : Y.Matches (.perm (.unitR A)) X := by
    simpa only [Y, ten_unitR] using Matches.perm (.unitR A) Y
  have hc := (Carry.one (X:=X)).kron (.cost .refl k)
  simp only [kron_smul, kron_one, ten_shift] at hc
  exact (m.carry (m.shift s) (by simp)).mpr hc

theorem Carry.smul {f} (hf : X.Carry f Y) {r : ℕ → ℂ}
    (h : e.Pays (fun i => ‖r i‖) 0) : X.Carry (r • f) Y := by
  simpa using hf.mm (.scalar h Y)

theorem Carry.neg {f} (hf : X.Carry f Y) : X.Carry (-f) Y := by
  have h : e.Pays (fun i => ‖(-1 : ℕ → ℂ) i‖) 0 := by simp; exact .const _
  simpa using hf.smul h

theorem Carry.amp {f} (hf : X.Carry f Y) (C : Slot) [Live C] :
    (X.amp C).Carry (f ⍟ (1 : Op C C)) (Y.amp C) :=
  hf.kron .one

theorem Carry.mix (h : e.Peers B C) {f : Op C B} {s} (hf : e.Cost f s)
    (X : Cloud e A) :
    (X.amp B).Carry ((1 : Op A A) ⍟ f) (H2.shift s (X.amp C)) := by
  simpa only [Cloud.amp, ten_shift] using (Carry.one (X:=X)).kron (.cost h hf)

end Cloud

theorem Env.Ready.bidi (h : e.Peers A B)
    {u : BasisChange C A} {v : BasisChange D B} (hu : e.Ready u) (hv : e.Ready v) :
    e.Ready (u.bidi v) :=
  (Matches.bidi h (hu.admits.peers.symm.trans (h.trans hv.admits.peers))
    (.act hu 0) (.act hv 0)).ready

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
