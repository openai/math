module

public import OAI.NumberTheory.Langlands.ED.Section.Branch
import OAI.NumberTheory.Langlands.ED.Section.Short
import OAI.NumberTheory.Langlands.SbFactor

/-!
# Positivity after high diagonal twist

Every bundle is positive after a sufficiently forward twist. Instead of
a cohomological argument we use the same dropping-of-axes trick as in
pencil effacement. Starting with a full rectangular section, some power
of it acts through a positive. We drop axes in turn: two ways to complete
a partial rectangle give a Koszul square calculation (`square_of_pair`),
producing a factorization for the partial rectangle itself.

Only copresentation, power effacement, tensoring and pencils are used
here (no section functor theorem).
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ED.Section

open scoped Ac
open Mor bip

variable {C : Ac} [Abel C]

/-- Factorization ideal through a class of objects. -/
def Factors (P : C → Prop) {X Y : C} (f : Mor X Y) : Prop :=
  ∃ (A : C) (g : Mor X A) (h : Mor A Y), P A ∧ g ≫ₐ h = f

namespace Factors

variable {P : C → Prop} {A B T X Y Z : C}

omit [Abel C] in
lemma post {f : Mor X Y} (hf : Factors P f) (g : Mor Y Z) :
    Factors P (f ≫ₐ g) := by
  obtain ⟨A,s,t,h,rfl⟩ := hf
  exact ⟨A,s,t ≫ₐ g,h,(Mor.seq_assoc ..).symm⟩

omit [Abel C] in
lemma pre {f : Mor Y Z} (hf : Factors P f) (g : Mor X Y) :
    Factors P (g ≫ₐ f) := by
  obtain ⟨A,s,t,h,rfl⟩ := hf
  exact ⟨A,g ≫ₐ s,t,h,Mor.seq_assoc ..⟩

lemma of_id (hp : Closed P) (h : Factors P (aid X)) : P X :=
  let ⟨_,_,_,k,e⟩ := h; hp.retract k _ _ e

lemma left {i : Mor A B} {p : Mor B T} (s : ShortExactA i p)
    (hp : Closed P) (ha : P A)
    {f : Mor X B} (hf : Factors P (f ≫ₐ p)) : Factors P f := by
  obtain ⟨Y,u,v,hy,h⟩ := hf
  -- pullback `v` along `p`
  let d := desc p (-v)
  let k := d.ker.incl
  have lift {Z} (a : Mor Z B) (b : Mor Z Y) (e : b ≫ₐ v = a ≫ₐ p) :
      ∃ m, m ≫ₐ k = bip.lift a b :=
    ⟨_, d.exact_ker.lift_seq d.ker.incl_monic _ (by simp [d, bip.lift, add_seq, e])⟩
  obtain ⟨m, hm⟩ := lift i 0 (by simp [s.exact.seq_eq_zero])
  obtain ⟨n, hn⟩ := lift f u h
  have t : ShortExactA m (k ≫ₐ snd) := by
    have M (a) : k (m a) = pair (i a) (0 : El Y) := by simpa using Mor.congr hm a
    refine ⟨?_,?_,?_⟩
    · rw [monic_iff]
      intro a h
      have := M a
      rw [h, Mor.map_zero, eq_comm, pair_eq_zero] at this
      exact s.monic.eq_zero.mp this.1
    · intro x
      rw [seq_apply]
      constructor
      · intro hx
        have hz : d (k x) = 0 := d.exact_ker.apply_eq_zero x
        have : p (fst.act (k x)) = 0 := by simpa [d,hx] using hz
        obtain ⟨a, ha⟩ := s.exact.exists_of_eq_zero this
        have : k (m a) = k x := by rw [M, ha, ← hx, pair_eta]
        exact ⟨a, d.ker.incl_monic this⟩
      · rintro ⟨a,rfl⟩
        simp [M]
    · intro y
      obtain ⟨b,hb⟩ := s.epic (v y)
      obtain ⟨x,hx⟩ := d.exact_ker.exists_of_eq_zero
        (show d (pair b y) = 0 by simp [d,hb])
      change k x = _ at hx
      exact ⟨x,by simp [hx]⟩
  exact ⟨_, n, k ≫ₐ fst, hp.extension ha hy t, by rw [← Mor.seq_assoc, hn]; simp⟩

/-- Factorization by crossing a short exact sequence. -/
lemma crossing {i : Mor A B} {p : Mor B T} (s : ShortExactA i p)
    (hp : Closed P) {f : Mor X B} {g : Mor B Z}
    (hf : Factors P (f ≫ₐ p)) (hg : Factors P (i ≫ₐ g)) :
    Factors P (f ≫ₐ g) := by
  obtain ⟨Y,u,v,hy,h⟩ := hg
  obtain ⟨_,_,_,b,t,_,he,k⟩ := push s u
  obtain ⟨m,hm,_⟩ := factor_push k g v h.symm
  rw [← hm, ← Mor.seq_assoc]
  apply post _ m
  apply left t hp hy
  rwa [Mor.seq_assoc, he]

end Factors

namespace Deck

open Division Division.Laws

variable {d : Type} [Fintype d] [Division] [Laws]
  {J : Deck d C} {D D' : Set (Width d)}

lemma Pos.twist {M} (hp : J.Pos D M) {W}
    (h : ∀ V ∈ D, W + V ∈ D') :
    J.Pos D' (J.tensor (J.line W) M) :=
  hp.map (J.preserves (J.vb_line W)) (J.closed_pos _)
    fun V hv => (Pos.line (h V hv)).iso (J.mul W V).symm

lemma twist_front {M} (hp : J.Pos D M) (hd : Front D)
    {W} (hw : Forward W) : J.Pos D (J.tensor (J.line W) M) :=
  hp.twist (fun V hv => add_comm V W ▸ hd.add hv hw)

lemma shift_factor (hd : Front D) {M : C} {U V} (f : Arrow U V)
    (hf : Factors (J.Pos D) ((J.tensor M).map (J.line.map f)))
    {W} (hw : Forward W) :
    Factors (J.Pos D) ((J.tensor M).map (J.line.map (Division.tensor (Division.id W) f))) := by
  let F := J.tensor M
  let G := J.tensor (J.line W)
  have hg : Factors (J.Pos D) (G.map (F.map (J.line.map f))) := by
    obtain ⟨X,a,b,hx,e⟩ := hf
    exact ⟨_,_,_,twist_front hx hd hw, (G.map_seq a b).symm.trans (congrArg G.map e)⟩
  let α : AI (F.seq G) (G.seq F) := J.exchange _ _
  have hg' : Factors (J.Pos D) (F.map (G.map (J.line.map f))) := by
    change Factors _ ((G.seq F).map _)
    rw [← IsoA.inv_hom_seq (α.app _) ((G.seq F).map _), ← α.natural]
    exact (hg.post _).pre _
  rw [← IsoA.inv_hom_seq (J.mul W U) (J.line.map _), ← J.mul_nat, AF.map_seq, AF.map_seq]
  exact (hg'.post _).pre _

/-- Symbol acting on M through a positive from one point onwards. -/
def Eventually (J : Deck d C) (D : Set (Width d)) (M : C) (z : Sec d) : Prop :=
  ∃ (U V : Width d) (f : Arrow U V), symbol f = z ∧ Forward U ∧
    Factors (J.Pos D) ((J.tensor M).map (J.line.map f))

variable {M : C} {z : Sec d}

lemma Eventually.tail (h : J.Eventually D M z) (hd : Front D) :
    ∃ U, Forward U ∧ ∀ ⦃V⦄, Forward (V-U) →
      ∀ ⦃W⦄ (g : Arrow V W), symbol g = z →
        Factors (J.Pos D) ((J.tensor M).map (J.line.map g)) := by
  obtain ⟨U,W,f,rfl,hu,h⟩ := h
  refine ⟨U,hu,?_⟩
  intro V hv X g hg
  obtain ⟨A, rfl⟩ : ∃ A, V = A + U := ⟨_, (sub_add_cancel _ _).symm⟩
  have e : X = A + W := by
    apply (sub_left_inj (a := A + U)).mp
    rw [← width_symbol g, hg, width_symbol, add_sub_add_left_eq_sub]
  subst X
  have : g = Division.tensor (Division.id A) f :=
    symbol_injective (by rw [hg, symbol_tensor, symbol_id, one_mul])
  rw [this]
  rw [add_sub_cancel_right] at hv
  exact shift_factor hd f h hv

lemma Eventually.mul (h : J.Eventually D M z) (u : Sec d) :
    J.Eventually D M (z * u) := by
  obtain ⟨U,V,f,rfl,hu,h⟩ := h
  refine ⟨_,_, comp f (arr u rfl), ?_, hu, ?_⟩
  · rw [symbol_comp, symbol_at]
  · rw [J.line_comp, AF.map_seq]
    exact h.post _

lemma Eventually.of_le {n m : ℕ} (h : J.Eventually D M (z ^ n)) (hle : n ≤ m) :
    J.Eventually D M (z ^ m) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hle
  rw [pow_add]
  exact h.mul _

lemma eventually_ample (hd : Front D) (hm : J.vb M) (hz : z.width = ample d) :
    ∃ n : ℕ, J.Eventually D M (z ^ n) := by
  obtain ⟨W,hw⟩ := hd.ne
  obtain ⟨k,_,i,_,_,hp,s⟩ :=
    J.embed ((J.preserves hm).obj (J.vb_line 0)) W
  obtain ⟨n,f,hf,g,hg⟩ := J.efface hm hp s z hz
  have hl := hd.add hw (forward_ample.nsmul k)
  exact ⟨n, _, _, f, hf, .zero, _, i, g, (J.closed_pos _).copies (.line hl) _, hg⟩

/-- If factors for zs and zt (s,t common power on one axis) are
available, z² also acts through a positive after a forward twist.
Use a Koszul sequence with arrows s,t; insert z into the second copy
of the middle term, and apply z out of the same copy. The composite
with the surjection is zs; with the injection is tz. -/
lemma square_of_pair (hd : Front D) (hm : J.vb M) (hz : Forward z.width)
    (j : d) (n : ℕ)
    (hs : J.Eventually D M (z * s' j ^ n))
    (ht : J.Eventually D M (z * t' j ^ n)) :
    J.Eventually D M (z * z) := by
  let Q := n • ED.axis j
  let x := s' j ^ n
  let y := t' j ^ n
  change J.Eventually D M (z * x) at hs
  change J.Eventually D M (z * y) at ht
  have xw : x.width = Q := by rw [width_pow, width_s']
  have yw : y.width = Q := by rw [width_pow, width_t']
  have hq : Forward Q := (.axis j : Forward (ED.axis j)).nsmul _
  obtain ⟨U,hu,hx⟩ := hs.tail hd
  obtain ⟨V,hv,hy⟩ := ht.tail hd
  let W := (U + V) + Q
  let B := W + z.width
  let A := (U + V) + z.width
  have ea : A + Q = B := add_right_comm ..
  have hw : Forward W := (hu.add hv).add hq
  have hwu : Forward (W - U) := by
    dsimp only [W]
    rw [add_assoc, add_sub_cancel_left]
    exact hv.add hq
  have hav : Forward (A - V) := by
    dsimp only [A]
    rw [add_comm U, add_assoc, add_sub_cancel_left]
    exact hu.add hz
  let a : Arrow A B := arr x (by rw [xw, ea])
  let b : Arrow A B := arr y (by rw [yw, ea])
  let c : Arrow B (B+Q) := arr x (by rw [xw])
  let e : Arrow B (B+Q) := arr y (by rw [yw])
  let f : Arrow W B := arr z rfl
  let g : Arrow B (B+z.width) := arr z rfl
  have sa : symbol a = x := symbol_at ..
  have sb : symbol b = y := symbol_at ..
  have sc : symbol c = x := symbol_at ..
  have se : symbol e = y := symbol_at ..
  have sf : symbol f = z := symbol_at ..
  have sg : symbol g = z := symbol_at ..
  have s := (J.preserves hm).short (J.vb_line _) (J.vb_line _)
    (J.axis_power j n a b c e sa sb (sc.trans sa.symm) (se.trans sb.symm))
  refine ⟨_,_,comp f g,by rw [symbol_comp, sf, sg],hw,?_⟩
  have mid :
      J.line.map (comp f g) = (J.line.map f ≫ₐ (inr : Mor _ (bip (J.line B) _))) ≫ₐ
        snd ≫ₐ J.line.map g := by simp [J.line_comp]
  rw [mid, AF.map_seq]
  apply Factors.crossing s (J.closed_pos _)
  · rw [← AF.map_seq, Mor.seq_assoc, inr_desc, ← J.line_comp]
    exact hx hwu _ (by rw [symbol_comp, sf, sc])
  · rw [← AF.map_seq, ← Mor.seq_assoc, lift_snd, ← J.line_comp]
    exact hy hav _ (by rw [symbol_comp, sb, sg, mul_comm])

lemma eventually_one (hd : Front D) (hm : J.vb M) :
    J.Eventually D M 1 := by
  suffices ∃ n : ℕ, J.Eventually D M (1 ^ n) by
    obtain ⟨n,h⟩ := this
    rwa [one_pow] at h
  apply drop_axes (fun z => ∃ n : ℕ, J.Eventually D M (z ^ n))
  · exact fun _ => eventually_ample hd hm
  rintro z hz j ⟨m,h⟩ ⟨n,k⟩
  use max m n + max m n
  rw [pow_add]
  apply square_of_pair hd hm (hz.pow _) j (max m n)
  · rw [← mul_pow]
    exact h.of_le (le_max_left ..)
  · rw [← mul_pow]
    exact k.of_le (le_max_right ..)

/-- Positivity after sufficiently forward twist. -/
theorem pos_high (hd : Front D) (hm : J.vb M) :
    ∃ n : ℕ, ∀ U : Width d, Forward (U - n • ample d) →
      J.Pos D (J.tensor M (J.line U)) := by
  obtain ⟨W,hw,h⟩ := (eventually_one hd hm).tail hd
  obtain ⟨n,hn⟩ := hw.high
  refine ⟨n,fun U hu => ?_⟩
  have hf : Forward (U - W) := by simpa using hu.add hn
  have k := h hf (Division.id U) (symbol_id U)
  rw [J.line_id, AF.map_aid] at k
  exact k.of_id (J.closed_pos _)

/-- A front stable under backward shifts by 2I has all bundles positive. -/
theorem pos_all (hd : Front D)
    (h : ∀ (n : ℕ) W, W ∈ D → -(n • ample d) + W ∈ D) (hm : J.vb M) :
    J.Pos D M := by
  obtain ⟨n,hn⟩ := pos_high hd hm
  let U := n • ample d
  have p := hn U (by change Forward (U-U); rw [sub_self]; exact .zero)
  have p' := (p.twist (h n)).iso ((J.exchange M (J.line (-U))).app (J.line U))
  have p'' : J.Pos D (J.tensor M (J.line (-U + U))) :=
    p'.iso ((J.tensor M).iso (J.mul (-U) U))
  rw [neg_add_cancel] at p''
  exact p''.iso (J.unit M)

end Deck

end OAI.NumberTheory.Langlands.ED.Section
