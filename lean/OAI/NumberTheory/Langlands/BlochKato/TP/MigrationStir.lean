module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Transfer.Spin
public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Transfer.Ink

/-!
# Commutation for transferred operations and mixing

If the row square commutes on the support of a matrix, we get the corresponding
Stirs commutation for fleets. Row fees need not agree.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

open Filter Scale Studio
open scoped ENNReal

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
variable {E : ℕ → Point} {s : ℕ → ℝ≥0∞} {κ : ℕ → Cardinal.{0}}
  (T : Point.Transfer E uf.ultra s κ) (I : Batch)
  (F : ∀ n, Fabric (E n).R (Paint K))

open DC

variable {c : Set (HD I K)} {c' : RowSeq I (Set (Paint K))}
variable {d : HD I K} {d' : RowSeq I (Paint K)}

namespace Studio

variable {I}

lemma Cart.rows_eq (hc : Cart c c') {m : I.Mix} (h : Spread m c) :
    ∀ᶠ n in uf.f, ∀ i j, m.val n i j ≠ 0 → c' n i = c' n j := by
  filter_upwards [hc.eventually, (eventually_all_finite hc.finite).mpr
    (fun x hx => ((draw x).laid _).mp (h x hx))] with n a b i j k
  rw [← a, ← a]
  exact Set.image_congr (fun x hx => b x hx i j k)

namespace Fabric

variable {R D : Type} [Ring R] [AddCommGroup D] [PartialOrder D]

open Classical in
def slotJump (A : Fabric R D) (t : Set D) (e : D) {s : Set D} {a : D}
    (x : A.slot s a) : A.slot t e :=
  if h : s = t ∧ a = e then h.1 ▸ h.2 ▸ x else 0

lemma slotJump_self (A : Fabric R D) {s : Set D} {a : D}
    (x : A.slot s a) : A.slotJump s a x = x := by simp [slotJump]

variable {A B : Fabric R D} {s t : Set D} {p q p' q' r r' : D}

lemma slotJump_map [IsOrderedAddMonoid D] (f : A.Op B s r) (g : A.Op B t r')
    (st : s = t) (hp : p = p') (hq : q = q')
    (eq : ∀ a b (h : a + r ≤ b) (k : a + r' ≤ b), HEq (f.map h) (g.map k))
    (h : p+r ≤ q) (k : p'+r' ≤ q') (x : A.slot t p') :
    B.slotJump s q ((g.map k).f x) = (f.map h).f (A.slotJump s p x) := by
  subst t p' q'
  rw [slotJump_self, slotJump_self, eq_of_heq (eq _ _ h k)]

open Classical in
def wJump (A : Fabric R D) (q : D) {p : D} (x : (A.w p).space) : (A.w q).space :=
  if h : p = q then h ▸ x else 0

lemma slotJump_rf (st : s = t) (e : p = q) (x : (A.w q).space) :
    A.slotJump s p ((A.rf t q).f x) = (A.rf s p).f (A.wJump p x) := by
  subst t q
  rw [slotJump_self]
  simp [wJump]

omit [AddCommGroup D] in
lemma wJump_val (e : p = q) (x : (A.w q).space) : (A.wJump p x).val = x.val := by
  subst q
  simp [wJump]

end Fabric
end Studio

namespace Point.Transfer

local notation "FF" => fun n (_ : I n) => F n

lemma rep_act (hc : Cart c c') (hd : Draw d d')
    {m : I.Mix} (s : Spread m c) (h : Laid m d) (x) :
    ∀ᶠ ω in T.env, ∀ i,
      (T.slotChart FF hc hd).rep (((T.fleetSpin I F).act m c d).f x) ω i =
        ∑ j, m.val (T.idx ω) i j • (F _).slotJump (c' _ i) (d' _ i)
          ((T.slotChart FF hc hd).rep x ω j) := by
  obtain ⟨x, rfl⟩ := (T.fleet FF).rf_surj c d x
  let y : ((T.fleet FF).w d).space := ⟨_, (T.fleetSpin I F).stay h _ x.property⟩
  rw [Fabric.Spin.act_rf _ s h]
  filter_upwards [T.zoom_rf FF hc hd x, T.zoom_rf FF hc hd y,
    T.rep_wChart FF hd x, T.rep_wChart FF hd y, T.rep_fleetSpin I F m x.val,
    T.eventually (hc.rows_eq s), T.eventually ((hd.laid m).mp h)]
    with ω a b u v f cst dst i
  have eq : (T.wChart FF hd).rep y ω i =
      ∑ j, m.val _ i j • (F _).wJump (d' _ i) ((T.wChart FF hd).rep x ω j) := by
    apply Subtype.ext
    rw [v, f, Submodule.coe_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases e : m.val _ i j = 0
    · simp [e]
    · rw [Submodule.coe_smul_of_tower, Fabric.wJump_val (dst i j e), u]
  rw [b, eq, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_zsmul, a]
  by_cases e : m.val _ i j = 0
  · simp [e]
  · rw [Fabric.slotJump_rf (cst i j e) (dst i j e)]

variable (G : ∀ n, Fabric (E n).R (Paint K))
local notation "GG" => fun n (_ : I n) => G n

variable {T I F G} {r : HD I K} {r' : RowSeq I (Paint K)}

lemma InksOp.stirs {hc : Cart c c'} {hr : Draw r r'} {f g}
    (a : T.InksOp FF GG hc hr f g) (m : I.Mix)
    (h : Spread m c → ∀ᶠ n in uf.f, ∀ i j, m.val n i j ≠ 0 → c' n i = c' n j →
      ∀ d e (hi : d+r' n i ≤ e) (hj : d+r' n j ≤ e),
        HEq ((g n i).map hi) ((g n j).map hj)) :
    f.Stirs (T.fleetSpin I F) (T.fleetSpin I G) m := by
  apply Fabric.Op.Stirs.of_spread
  intro s d e k ld le x
  have hd := draw d
  have he := draw e
  refine ((T.slotChart GG hc he).eq_iff _ _).mpr ?_
  filter_upwards [a hd he k x, a hd he k (((T.fleetSpin I F).act m c d).f x),
    T.rep_act I F hc hd s ld x, T.rep_act I G hc he s le ((f.map k).f x),
    T.eventually (((hd.add hr).le he).mp k),
    T.eventually ((hd.laid m).mp ld), T.eventually ((he.laid m).mp le),
    T.eventually (hc.rows_eq s), T.eventually (h s)] with ω b z p q l u v w j i
  rw [q, z i (l i), p, map_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [map_zsmul, b t (l t)]
  by_cases e : m.val _ i t = 0
  · simp [e]
  · rw [Fabric.slotJump_map _ _ (w i t e) (u i t e) (v i t e) (j i t e (w i t e)) (l i)]

variable (T)

lemma inks_carries {J : ℕ → Type} {s : Set (HD J K)} {s' : RowSeq J (Set (Paint K))}
    {p : HD J K} {p' : RowSeq J (Paint K)}
    {A B : ∀ n, J n → Fabric (E n).R (Paint K)}
    (hs : Cart s s') (hp : Draw p p')
    {f : ∀ n i, (A n i).A ⟶d (B n i).A}
    (hf : (T.fleet A).Carries (T.fleet B) (T.dcMap f) p)
    {g : ∀ n i, (A n i).Op (B n i) (s' n i) (p' n i)}
    (h : ∀ᶠ n in uf.f, ∀ i, ∃ k : (A n i).Carries (B n i) (f n i) (p' n i), g n i = k.op _) :
    T.InksOp A B hs hp (hf.op s) g := by
  intro d e d' e' hd he le x
  filter_upwards [rep_carries hs hd he hf le x, T.eventually h] with ω a b i l
  obtain ⟨k, eq⟩ := b i
  rw [eq]
  exact a i _ k l

end Point.Transfer

end OAI.NumberTheory.Langlands.BlochKato.TP
