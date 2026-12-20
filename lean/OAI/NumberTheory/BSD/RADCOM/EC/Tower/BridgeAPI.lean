module
public import OAI.NumberTheory.BSD.RADCOM.EC.Tower.Bridge
import OAI.NumberTheory.BSD.RADCOM.EC.Tower.Standard

/-!
# Basic bridge API

Multiplicativity and injectivity both ways, base-point freeness,
`T.levelEquiv`. Also see `Bridge` fields for ordinary pullback and renaming.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Tower

open AG

variable {T : Tower} {D : ℕ} {W V : HMat ℕ} {s t : T.X.Fn} {a b : T.A}

section

variable [T.CoreBridge]

lemma levelLine_strict (h : (D ^ 2 • W).Standard True color) :
    T.Strict (T.levelLine D W) := ⟨_,T.levelLine_strictWidth h⟩

lemma levelLine_neg (h : (D ^ 2 • W).Standard True color) :
    T.levelLine D (-W) = -T.levelLine D W := by
  have h' : (D ^ 2 • -W).Standard True color := by rw [smul_neg]; exact h.neg
  rw [eq_neg_iff_add_eq_zero, ← T.levelLine_add h' h, neg_add_cancel, T.levelLine_zero]

lemma levelLine_sub (hW : (D ^ 2 • W).Standard True color)
    (hV : (D ^ 2 • V).Standard True color) :
    T.levelLine D (W - V) = T.levelLine D W - T.levelLine D V := by
  rw [sub_eq_add_neg, sub_eq_add_neg, T.levelLine_add hW, T.levelLine_neg hV]
  rw [smul_neg]; exact hV.neg

lemma levelLine_nsmul (h : (D ^ 2 • W).Standard True color) (n : ℕ) :
    T.levelLine D (n • W) = n • T.levelLine D W := by
  induction n with
  | zero => rw [zero_smul, zero_smul, T.levelLine_zero]
  | succ n ih =>
    rw [succ_nsmul, succ_nsmul, T.levelLine_add _ h, ih]
    rw [smul_comm]; exact h.nsmul n

lemma one_levelLine (D : ℕ) : 1 ∈ (T.levelLine D 0).sects := by
  rw [T.levelLine_zero]; exact Line.one_mem

lemma mul_levelLine (hW : (D ^ 2 • W).Standard True color)
    (hV : (D ^ 2 • V).Standard True color)
    (hs : s ∈ (T.levelLine D W).sects) (ht : t ∈ (T.levelLine D V).sects) :
    s * t ∈ (T.levelLine D (W + V)).sects := by
  rw [T.levelLine_add hW hV]
  exact Line.mul_mem hs ht

lemma pow_levelLine (hW : (D ^ 2 • W).Standard True color)
    (hs : s ∈ (T.levelLine D W).sects) (n : ℕ) :
    s ^ n ∈ (T.levelLine D (n • W)).sects := by
  rw [T.levelLine_nsmul hW]
  exact Line.pow_mem hs n

lemma ofLevel_mem (hD : 0 < D) (hW : (D ^ 2 • W).Standard True color) (s : T.X.Fn) :
    T.ofLevel D W s ∈ T.level D W :=
  CoreBridge.ofSection_level_mem hD hW s

lemma levelSection_ofLevel (hD : 0 < D) (hW : (D ^ 2 • W).Standard True color)
    (hs : s ∈ (T.levelLine D W).sects) :
    T.levelSection D W (T.ofLevel D W s) = s :=
  CoreBridge.levelSection_ofSection hD hW hs

lemma ofLevel_levelSection (ha : a ∈ T.level D W) :
    T.ofLevel D W (T.levelSection D W a) = a :=
  CoreBridge.ofSection_levelSection ha

lemma ofLevel_one (hD : 0 < D) : T.ofLevel D 0 1 = 1 := by
  rw [ofLevel, T.levelLine_zero, T.ofSection_one hD]

lemma ofLevel_mul (hD : 0 < D) (hW : (D ^ 2 • W).Standard True color)
    (hV : (D ^ 2 • V).Standard True color)
    (hs : s ∈ (T.levelLine D W).sects) (ht : t ∈ (T.levelLine D V).sects) :
    T.ofLevel D (W + V) (s * t) = T.ofLevel D W s * T.ofLevel D V t := by
  rw [ofLevel, T.levelLine_add hW hV]
  exact T.ofSection_mul hD (T.levelLine_strict hW) (T.levelLine_strict hV) hs ht

lemma ofLevel_pow (hD : 0 < D) (hW : (D ^ 2 • W).Standard True color)
    (hs : s ∈ (T.levelLine D W).sects) (n : ℕ) :
    T.ofLevel D (n • W) (s ^ n) = T.ofLevel D W s ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, zero_smul, T.ofLevel_one hD]
  | succ n ih =>
    rw [succ_nsmul, pow_succ, pow_succ, T.ofLevel_mul hD _ hW (T.pow_levelLine hW hs n) hs, ih]
    rw [smul_comm]; exact hW.nsmul n

lemma ofLevel_inj (hD : 0 < D) (hW : (D ^ 2 • W).Standard True color) :
    Set.InjOn (T.ofLevel D W) (T.levelLine D W).sects :=
  T.ofSection_inj hD (T.levelLine_strict hW)

lemma ofLevel_bpf (hD : 0 < D) (hW : (D ^ 2 • W).Standard True color)
    (hV : (D ^ 2 • V).Standard True color)
    (hs : s ∈ (T.levelLine D W).sects) (ht : t ∈ (T.levelLine D V).sects) :
    T.Bpf (T.ofLevel D W s) (T.ofLevel D V t) ↔ AG.Bpf s t :=
  T.ofSection_bpf hD (T.levelLine_strict hW) (T.levelLine_strict hV) hs ht

lemma ofLevel_range (hD : 0 < D) (hW : (D ^ 2 • W).Standard True color) :
    (T.ofLevel D W).range = T.level D W := by
  ext a
  constructor
  · rintro ⟨s,rfl⟩
    exact T.ofLevel_mem hD hW s
  · exact fun ha => ⟨_, T.ofLevel_levelSection ha⟩

lemma levelSection_one (hD : 0 < D) : T.levelSection D 0 1 = 1 := by
  nth_rw 1 [← T.ofLevel_one hD]
  exact T.levelSection_ofLevel hD (by rw [smul_zero]; exact .zero) (T.one_levelLine D)

lemma levelSection_inj : Set.InjOn (T.levelSection D W) (T.level D W) := by
  intro a ha b hb e
  exact (T.ofLevel_levelSection ha).symm.trans
    ((congrArg (T.ofLevel D W) e).trans (T.ofLevel_levelSection hb))

lemma levelSection_eq_zero (ha : a ∈ T.level D W) :
    T.levelSection D W a = 0 ↔ a = 0 := by
  simpa only [map_zero] using (levelSection_inj.eq_iff ha (T.level D W).zero_mem)

lemma ofLevel_eq_iff (hD : 0 < D) (hW : (D ^ 2 • W).Standard True color)
    (hs : s ∈ (T.levelLine D W).sects) (ha : a ∈ T.level D W) :
    T.ofLevel D W s = a ↔ s = T.levelSection D W a := by
  constructor
  · rintro rfl
    exact (T.levelSection_ofLevel hD hW hs).symm
  · rintro rfl
    exact T.ofLevel_levelSection ha

def levelEquiv (T : Tower) [T.CoreBridge] (hD : 0 < D) (hW : (D ^ 2 • W).Standard True color) :
    T.level D W ≃ₗ[KB] (T.levelLine D W).sects where
  toFun a := ⟨T.levelSection D W a, T.levelSection_mem _ _ _⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)
  invFun s := ⟨T.ofLevel D W s, T.ofLevel_mem hD hW s⟩
  left_inv a := Subtype.ext (T.ofLevel_levelSection a.property)
  right_inv s := Subtype.ext (T.levelSection_ofLevel hD hW s.property)

lemma levelEquiv_apply (hD : 0 < D) (hW : (D ^ 2 • W).Standard True color)
    (a : T.level D W) :
    (T.levelEquiv hD hW a).val = T.levelSection D W a := rfl

lemma levelEquiv_symm_apply (hD : 0 < D) (hW : (D ^ 2 • W).Standard True color)
    (s : (T.levelLine D W).sects) :
    ((T.levelEquiv hD hW).symm s).val = T.ofLevel D W s := rfl

variable [T.Levels]

lemma levelSection_mul (ha : a ∈ T.level D W) (hb : b ∈ T.level D V) :
    T.levelSection D (W + V) (a*b) = T.levelSection D W a * T.levelSection D V b := by
  obtain rfl | ha0 := eq_or_ne a 0
  · simp
  obtain rfl | hb0 := eq_or_ne b 0
  · simp
  obtain ⟨hD,hW⟩ := T.level_standard ha ha0
  obtain ⟨-,hV⟩ := T.level_standard hb hb0
  have hs := T.levelSection_mem D W a
  have ht := T.levelSection_mem D V b
  apply Eq.symm
  apply (T.ofLevel_eq_iff hD (by rw [smul_add]; exact hW.add hV)
    (T.mul_levelLine hW hV hs ht) (T.mul_level ha hb)).mp
  rw [T.ofLevel_mul hD hW hV hs ht, T.ofLevel_levelSection ha, T.ofLevel_levelSection hb]

lemma levelSection_pow (hD : 0 < D) (ha : a ∈ T.level D W) (n : ℕ) :
    T.levelSection D (n • W) (a ^ n) = T.levelSection D W a ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, zero_smul, T.levelSection_one hD]
  | succ n ih =>
    rw [succ_nsmul, pow_succ, pow_succ, T.levelSection_mul (T.pow_level hD ha n) ha, ih]

private lemma levelSection_bpf_aux {D'} (e : D' = max D 1)
    (ha : a ∈ T.level D W) :
    ∃ V, (D' ^ 2 • V).Standard True color ∧
      T.levelSection D W a ∈ (T.levelLine D' V).sects ∧
      T.ofLevel D' V (T.levelSection D W a) = a := by
  obtain rfl | ha0 := eq_or_ne a 0
  · exact ⟨0, by rw [smul_zero]; exact .zero, by simp⟩
  obtain ⟨hD,hW⟩ := T.level_standard ha ha0
  rw [e, max_eq_left hD]
  exact ⟨W,hW,T.levelSection_mem D W a,T.ofLevel_levelSection ha⟩

lemma levelSection_bpf (ha : a ∈ T.level D W) (hb : b ∈ T.level D V) :
    AG.Bpf (T.levelSection D W a) (T.levelSection D V b) ↔ T.Bpf a b := by
  obtain ⟨W',hW,hs,es⟩ := levelSection_bpf_aux rfl ha
  obtain ⟨V',hV,ht,et⟩ := levelSection_bpf_aux rfl hb
  rw [← T.ofLevel_bpf (by omega) hW hV hs ht, es, et]

end

variable [T.Bridge]

lemma pull_ofLevel {D' : ℕ} {P B : QMat ℕ ℕ}
    (hD : 0 < D) (hD' : 0 < D') (hW : (D ^ 2 • W).Doubled True color)
    (hB : B.Integral True color color) (e : D' • P = D • B)
    (hs : s ∈ (T.levelLine D W).sects) :
    T.pull P (T.ofLevel D W s) =
      T.ofLevel D' (W.pull P) (T.E.widthPull kbI color color (D ^ 2 • W) B s) := by
  have ha := T.ofLevel_mem hD hW.standard s
  have := T.ofLevel_levelSection (T.pull_level hD' hW hB e ha)
  rwa [T.levelSection_pull hD' hW hB e ha, T.levelSection_ofLevel hD hW.standard hs,
    eq_comm] at this

lemma ofLevel_transition [T.Levels] {n : ℕ} (hD : 0 < D) (hn : 0 < n)
    (hW : (D ^ 2 • W).Standard True color) (hs : s ∈ (T.levelLine D W).sects) :
    T.ofLevel (D*n) W (T.E.widthPullN kbI color (D ^ 2 • W) n s) =
      T.ofLevel D W s := by
  have ha := T.ofLevel_mem hD hW s
  have := T.ofLevel_levelSection (T.level_mono (Nat.mul_pos hD hn) ⟨n,rfl⟩ W ha)
  rwa [T.levelSection_transition hn ha, T.levelSection_ofLevel hD hW hs] at this

lemma ofLevel_sx (i : ℕ) :
    T.ofLevel 1 ((2:ℕ) • HMat.diagId {i})
      ((T.E.axis KB color i).comap ((T.curve i).sx KB)) = T.sx i := by
  rw [← T.levelSection_sx, T.ofLevel_levelSection (T.sx_level Nat.one_pos i)]

lemma levelSection_sx_eq (hD : 0 < D) (i : ℕ) :
    T.levelSection D ((2:ℕ) • HMat.diagId {i}) (T.sx i) =
      T.E.widthPullN kbI color ((2:ℕ) • HMat.diagId {i}) D
        ((T.E.axis KB color i).comap ((T.curve i).sx KB)) := by
  simpa only [one_mul, one_pow, one_smul, T.levelSection_sx] using
    T.levelSection_transition hD (T.sx_level Nat.one_pos i)

lemma ofLevel_sy (i : ℕ) :
    T.ofLevel 1 ((3:ℕ) • HMat.diagId {i})
      ((T.E.axis KB color i).comap ((T.curve i).sy KB)) = T.sy i := by
  rw [← T.levelSection_sy, T.ofLevel_levelSection (T.sy_level Nat.one_pos i)]

lemma levelSection_sy_eq (hD : 0 < D) (i : ℕ) :
    T.levelSection D ((3:ℕ) • HMat.diagId {i}) (T.sy i) =
      T.E.widthPullN kbI color ((3:ℕ) • HMat.diagId {i}) D
        ((T.E.axis KB color i).comap ((T.curve i).sy KB)) := by
  simpa only [one_mul, one_pow, one_smul, T.levelSection_sy] using
    T.levelSection_transition hD (T.sy_level Nat.one_pos i)

lemma ofLevel_sz (i : ℕ) :
    T.ofLevel 1 (.diagId {i})
      ((T.E.axis KB color i).comap ((T.curve i).sz KB)) = T.sz i := by
  rw [← T.levelSection_sz, T.ofLevel_levelSection (T.sz_level Nat.one_pos i)]

lemma levelSection_sz_eq (hD : 0 < D) (i : ℕ) :
    T.levelSection D (.diagId {i}) (T.sz i) =
      T.E.widthPullN kbI color (.diagId {i}) D
        ((T.E.axis KB color i).comap ((T.curve i).sz KB)) := by
  simpa only [one_mul, one_pow, one_smul, T.levelSection_sz] using
    T.levelSection_transition hD (T.sz_level Nat.one_pos i)

end OAI.NumberTheory.BSD.RADCOM.Tower
