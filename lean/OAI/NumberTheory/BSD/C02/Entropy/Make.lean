module
public import OAI.NumberTheory.BSD.C02.Entropy.Print
public import OAI.NumberTheory.BSD.C02.Entropy.Incarnation
import OAI.NumberTheory.BSD.C02.Entropy.BookOps
import OAI.NumberTheory.HeckeWeil.EN.Determinant
import OAI.NumberTheory.HeckeWeil.AR.Idempotent

/-!
# Pages from entropy

The emitters in each local cap give a domain to print. So do generic
indicators: stability under image is known and stability under preimage
follows by a similar argument.

Printing gives arithmetic pages. The loss inequality uses the determinant
inequality argument from EN.Determinant, retaining the cost on the
first grade, and applying the bound to a shear of the pair.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.C02.MakePages

open HeckeWeil.AR HeckeWeil.Ent

variable {s : HeckeWeil.Ent.Scale} {A B : Reg s}

variable [MapAPI]
variable {G : Geo s} [ProjLaw G] [EA G]

section Generic
variable [Conical G]

private theorem dil_le_push {f : Value A B} (hf : Quasi f)
    (x : Em G A) (b : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    dil t (push b f x) ≤ push (t*b) f (dil t x) := by
  rw [hf.le_push, Em.val_dil, Em.val_dil]
  exact ⟨(dil_mono t (hf.push_upper b x)).trans_eq (dil_anchor ht _), (hf.emit_push b x).dil t⟩

private theorem dil_push {f : Value A B} (hf : Quasi f)
    (x : Em G A) (b : ℝ) {t : ℝ} (ht : 0 < t) :
    dil t (push b f x) = push (t*b) f (dil t x) := by
  refine le_antisymm (dil_le_push hf x b ht.le) ?_
  rw [← dil_le_dil_iff (inv_pos.mpr ht), inv_dil_dil ht]
  simpa [inv_dil_dil ht, inv_mul_cancel_left₀ ht.ne'] using
    dil_le_push hf (dil t x) (t*b) (inv_nonneg.mpr ht.le)

private theorem push_ind {f : Value A B} (hf : Quasi f)
    (U : Obj (Em G A)) : IsInd (push 1 f (ind U)) := by
  have c := hf.push_cap zero_le_one (isInd_ind U).cap
  have p (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
      push 1 f (ind U) ⊓ anchor t = dil t (push 1 f (ind U)) := by
    rcases ht.eq_or_lt with h | h
    · subst t
      rw [inf_eq_right.mpr c.1, anchor_zero, dil_nonpos le_rfl]
    · rw [hf.push_lowering ht', dil_push hf _ _ h, mul_one, ← dil_ind_inf U ht ht', dil_one,
        hf.push_inf, hf.push_anchor, inf_eq_left.mpr (hf.push_upper ..)]
  rw [← ENProof.ind_of_scale_inf c p]
  exact isInd_ind _

variable (G) in
private abbrev generic : PrintDomain G where
  good := IsInd
  d := 1
  nonneg := zero_le_one
  closed _ := closed_isInd
  cap := IsInd.cap
  floor _ := by rw [anchor_zero]; exact isInd_zero
  ceiling _ := isInd_one
  inf := IsInd.inf
  sup := IsInd.sup
  image hf _ hy := by
    rw [← ind_cut_one hy, ← ENProof.ind_pullObj hf]
    exact isInd_ind _
  preimage hf _ hx := by
    rw [← ind_cut_one hx]
    exact push_ind hf _

end Generic

variable (G) in
private abbrev special (d : ℝ) : PrintDomain G where
  good := InCap 0 (max d 0)
  d := max d 0
  nonneg := le_max_right ..
  closed _ := isClosed_Icc
  cap := id
  floor _ := ⟨le_rfl, anchor_mono (le_max_right ..)⟩
  ceiling _ := ⟨anchor_mono (le_max_right ..), le_rfl⟩
  inf := InCap.inf
  sup := InCap.sup
  image hf _ := hf.pull_cap (le_max_right ..)
  preimage hf _ := hf.push_cap (le_max_right ..)

variable {K : NF} (M : Sys s K.wt)

/-- EN.Determinant.grade_det, keeping the height of the other grade in
the bound, and writing the loss in terms of the port rather than ker. -/
private theorem grading {z : Em M.G (A ×ₑ B)} (hz : InCap 0 1 z)
    (he : size z ^ 2 = len z) (S : Finset K.Pl)
    (d : K.Pl → ℝ) (hd : ∀ v, 0 ≤ d v) :
    M.emH z.port + M.emH z.ker +
      (↑(∑ v ∈ S, K.wt v * (len (M.emR v (dil (d v) z)).port - d v * len z.port) : ℝ)
        : WithTop ℝ)
    ≤ M.emH z := by
  have c (v) : charge (M.emR v) z (anchor (d v) ⊞ₑ anchor 0) =
      len (M.emR v (dil (d v) z)).port := by
    have l := ENProof.split_len (M.emR v (dil (d v) z))
    rw [((ENProof.arithmetic M _).ordered v).len, len_dil (hd v),
      ← ENProof.split_len z] at l
    rw [ENProof.charge_grade M hz he _ (hd v)]
    linarith only [l]
  have h := ENProof.em_aug_grade M S (fun v => anchor (d v)) (fun _ => anchor 0) z
  simp only [aug_zero_ref, c,
    fun v => ((ENProof.arithmetic M A).ordered v).charge_anchor_right,
    fun v => ((ENProof.arithmetic M B).ordered v).charge_anchor_right,
    zero_mul, mul_zero, Finset.sum_const_zero, neg_zero, WithTop.coe_zero, add_zero] at h
  rw [WT.le_slide, neg_neg, add_right_comm (M.emH z.port),
    add_assoc (M.emH z.port + _), ← WithTop.coe_add, neg_add_eq_sub] at h
  simpa only [mul_sub, Finset.sum_sub_distrib] using h

variable [M.FullEA]

private theorem twist_sq {f : Value A B} (hf : Quasi f)
    {x : Em M.G A} {y : Em M.G B} (hx : IsInd x) (hy : IsInd y) :
    size (twist f x y)^2 = len (twist f x y) := by
  rw [← Em.size_val, ← Em.len_val, hf.val_twist, Gate.size_act, Gate.len_act,
    size_sq_tensor, len_tensor, Em.size_val, Em.size_val, Em.len_val, Em.len_val,
    hx.2.2, hy.2.2]

private theorem height_twist {f : Value A B} (hf : Quasi f)
    (x : Em M.G A) (y : Em M.G B) :
    M.emH (twist f x y) = M.emH y + M.emH x := by
  rw [Sys.emH, hf.val_twist, M.h_act, M.h_tensor, add_comm]

private theorem local_twist {f : Value A B} (hf : Quasi f)
    (x : Em M.G A) (y : Em M.G B) (v : K.Pl) (t : ℝ) :
    M.emR v (dil t (twist f x y)) = twist f (M.emR v (dil t x)) (M.emR v (dil t y)) := by
  apply Em.ext
  simp [Sys.emR, hf.val_twist, ← Gate.act_dil, dil_tensor]

variable {M} (P : (generic M.G).Print)
variable (Q : ∀ v d, (special (M.L v) d).Print)

private theorem read_ind (X : P.Cut A) : IsInd (P.read X) := P.good X

private def label (X : P.Cut A) : Obj (Em M.G A) := cut (P.read X) 1

private theorem ind_label (X : P.Cut A) : ind (label P X) = P.read X :=
  ind_cut_one (read_ind P X)

private theorem label_le {X Y : P.Cut A} : label P X ≤ label P Y ↔ X ≤ Y := by
  rw [← ind_le_ind_iff, ind_label, ind_label, P.read_le]

private def labels (A : Reg s) : ShaFiniteness.RIso (P.Cut A) (Obj (Em M.G A)) where
  toOrderIso := OrderIso.ofSurjective (OrderEmbedding.ofMapLEIff (label P) (fun _ _ => label_le P))
    (by
      intro z
      obtain ⟨X,h⟩ := P.exists_read (ind z) (isInd_ind z)
      exact ⟨X, ind_inj.mp ((ind_label P X).trans h)⟩)
  len_eq X := by
    change len (label P X) = _
    rw [← len_ind, ind_label, P.len_read]

private theorem continuous_read (A : Reg s) : Continuous (P.read (A := A)) := by
  have c : Continuous (labels P A) := by
    apply Isometry.continuous
    apply Isometry.of_dist_eq
    intro x y
    simp only [dist_eq_d1, d1, gap, ← map_inf, (labels P A).len_eq]
  exact (continuous_ind.comp c).congr (ind_label P)

private def cost (X : P.Cut A) := M.emH (P.read X)

private theorem cost_lsc (A : Reg s) : LowerSemicontinuous (cost P (A := A)) :=
  (ENProof.arithmetic M A).lsc.comp (continuous_read P A)

private theorem read_prod (X : P.Cut A) (Y : P.Cut B) :
    P.read (P.prod X Y) = P.read X ⊞ₑ P.read Y := by
  rw [Book.prod, P.read_sup, P.read_map .fst, P.read_map .snd, pull_fst, pull_snd,
    Em.box_sup]
  simp only [sup_eq_left.mpr (read_ind P X).cap.1, sup_eq_left.mpr (read_ind P Y).cap.1,
    sup_eq_right.mpr (read_ind P Y).cap.1]

private theorem cost_prod (X : P.Cut A) (Y : P.Cut B) :
    cost P (P.prod X Y) = cost P X + cost P Y := by
  rw [cost, Sys.emH, read_prod, Em.val_box, M.h_tensor]
  rfl

private theorem cap_dil (X : P.Cut A) (v : K.Pl) (d : ℝ) :
    InCap 0 (max d 0) (M.emR v (dil (max d 0) (P.read X))) :=
  ((ENProof.arithmetic M A).ordered v).inCap
    (by simpa using (read_ind P X).cap.dil (le_max_right d 0))

private def spec (v : K.Pl) (d : ℝ) (X : P.Cut A) : (Q v d).Cut A :=
  ((Q v d).exists_read _ (cap_dil P X v d)).choose

section
variable (v : K.Pl) (d : ℝ)

private theorem read_spec (X : P.Cut A) :
    (Q v d).read (spec P Q v d X) = M.emR v (dil (max d 0) (P.read X)) :=
  ((Q v d).exists_read _ (cap_dil P X v d)).choose_spec

private theorem read_spec_eq (X : P.Cut A) :
    (Q v d).read (spec P Q v d X) = specialize (M.emR v) (labels P A X) d := by
  change _ = M.emR v (dil d (ind (label P X)))
  rw [read_spec, ind_label]
  rcases le_total 0 d with h | h
  · rw [max_eq_left h]
  · rw [max_eq_right h, dil_nonpos h, dil_nonpos le_rfl]

omit [MapAPI] in
private theorem reroute (f : Value A B) :
    ∃ g, Quasi g ∧ ∀ F : Book s, F.map f = F.map g := by
  by_cases hf : Quasi f
  · exact ⟨f,hf,fun _ => rfl⟩
  · exact ⟨0,.zero,fun F => by rw [F.map_junk hf, F.map_zero]⟩

private theorem spec_len (X : P.Cut A) :
    len (spec P Q v d X) = max d 0 * len X := by
  rw [← (Q v d).len_read, read_spec, ((ENProof.arithmetic M A).ordered v).len,
    len_dil (le_max_right ..), P.len_read]

private theorem spec_mono : Monotone (spec P Q v d (A := A)) := by
  intro X Y h
  rw [← (Q v d).read_le, read_spec, read_spec]
  exact (ENProof.arithmetic M A).mono v (dil_mono _ (P.read_le.mpr h))

private theorem spec_le (f : Value A B) (Y : P.Cut B) :
    ((Q v d).map f).map (spec P Q v d Y) ≤ spec P Q v d ((P.map f).map Y) := by
  obtain ⟨g,hf,h⟩ := reroute f
  rw [h (Q v d).toBook, h P.toBook]
  rw [← (Q v d).read_le, (Q v d).read_map hf, read_spec, read_spec, P.read_map hf]
  have s₁ := ENProof.specialization M hf v (label P Y) (max d 0)
  rwa [specialize, specialize, ENProof.ind_pullObj hf, ind_label] at s₁

end

private theorem generic_port {f : Value A B} (hf : Quasi f) (X : P.Cut B) (Y : P.Cut A) :
    (twist f (P.read Y) (P.read X)).port = P.read (X ⊓ (P.map f).comap Y) := by
  rw [P.read_inf, P.read_comap hf]
  exact hf.port_twist _ (read_ind P X).cap.2

private theorem generic_ker {f : Value A B} (hf : Quasi f) (X : P.Cut B) (Y : P.Cut A) :
    (twist f (P.read Y) (P.read X)).ker = P.read (Y ⊔ (P.map f).map X) := by
  rw [P.read_sup, P.read_map hf]
  exact hf.ker_twist (read_ind P Y).cap.1 _

private theorem special_port {f : Value A B} (hf : Quasi f) (X : P.Cut B) (Y : P.Cut A)
    (v : K.Pl) (d : ℝ) :
    (M.emR v (dil (max d 0) (twist f (P.read Y) (P.read X)))).port =
      (Q v d).read (spec P Q v d X ⊓ ((Q v d).map f).comap (spec P Q v d Y)) := by
  rw [local_twist M hf, (Q v d).read_inf, (Q v d).read_comap hf, read_spec, read_spec]
  exact hf.port_twist _ (cap_dil P X v d).2

private theorem loss_le (f : Value A B) (X : P.Cut B) (Y : P.Cut A)
    (S : Finset K.Pl) (d : K.Pl → ℝ) :
    cost P (X ⊓ (P.map f).comap Y) + cost P (Y ⊔ (P.map f).map X) +
      (↑(∑ v ∈ S, K.wt v * (
        len (spec P Q v (d v) X ⊓ ((Q v (d v)).map f).comap (spec P Q v (d v) Y))
        - max (d v) 0 * len (X ⊓ (P.map f).comap Y)) : ℝ) : WithTop ℝ)
    ≤ cost P X + cost P Y := by
  obtain ⟨g,hg,h⟩ := reroute f
  simp only [h, cost]
  have h₁ := grading M
    (hg.twist_cap (read_ind P Y).cap (read_ind P X).cap)
    (twist_sq M hg (read_ind P Y) (read_ind P X)) S
    (fun v => max (d v) 0) (fun v => le_max_right ..)
  simpa only [height_twist M hg, generic_port P hg, generic_ker P hg, special_port P Q hg,
    PrintDomain.Print.len_read] using h₁

private def build : Incarnation M where
  G := P.toBook
  L v d := (Q v d).toBook
  spec := spec P Q
  cost := cost P
  nonneg_ν v := (K.wt_pos v).le
  vol A := by
    change len (⊤ : P.Cut A) = _
    rw [← P.len_read, P.read_top, len_anchor, Em.rate_eq]
    exact mul_one _
  vol_L v d A := by
    change len (⊤ : (Q v d).Cut A) = _
    rw [← (Q v d).len_read, (Q v d).read_top, len_anchor, Em.rate_eq]
    exact mul_comm ..
  len_spec v d := spec_len P Q v d
  spec_mono v d {_} := spec_mono P Q v d
  map_spec_le v d := spec_le P Q v d
  cost_nonneg {A} X := (ENProof.arithmetic M A).nonneg (P.read X)
  cost_lsc := cost_lsc P
  cost_bot A := by rw [cost, P.read_bot]; exact (ENProof.arithmetic M A).anchor _
  cost_top A := by rw [cost, P.read_top]; exact (ENProof.arithmetic M A).anchor _
  cost_prod := cost_prod P
  loss_le := loss_le P Q
  e := labels P
  cost_eq X := congrArg M.emH (ind_label P X).symm
  loc {_ v d} := (Q v d).read
  len_loc {_ v d} := (Q v d).len_read
  loc_le_loc {_ v d} := (Q v d).read_le
  loc_inf {_ v d} := (Q v d).read_inf
  loc_sup {_ v d} := (Q v d).read_sup
  cap_loc {_ v d} := (Q v d).good
  exists_loc {_ v} d := (Q v d).exists_read
  loc_map {_ _ v d} := (Q v d).read_map
  loc_spec := read_spec_eq P Q

public theorem exists_incarnation (hr : StrictRealizer) (M : Sys s K.wt) [M.FullEA] :
    Nonempty (Incarnation M) :=
  ⟨build ((generic M.G).exists_print hr).some
    (fun v d => ((special (M.L v) d).exists_print hr).some)⟩

end OAI.NumberTheory.BSD.C02.MakePages
