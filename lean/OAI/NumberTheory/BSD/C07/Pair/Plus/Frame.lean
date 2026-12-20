module

public import OAI.NumberTheory.BSD.C07.Pair.Plus.Window
public import OAI.NumberTheory.BSD.C07.Payload.Settings
public import OAI.NumberTheory.BSD.C04.Packet.Point

/-!
# Rectangle rule

A packet frame of a window supplies the structure needed to display
every finite rectangle:

* packet families, in pairwise commuting local panels;
* individually lifted on the full fit set;
* width coordinates (also including the frozen axes) varying along
  per-axis steps, with ambient rank proportional to their product.

We work above a fixed anchor diagonal, and may impose a background
displayed cut if its family too has proportional dual length and is
stable for all panels. Then impose packets (dual meet) one by one,
preserving display by the join rule, which uses pointwise length
and specialization. The invariant is stability for all remaining
panels and separate affinity of dual length, proportional on each
remaining axis.
-/

@[expose] public section
noncomputable section

open OrderDual
open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage OAI.NumberTheory.ShaFiniteness.Stage.Obj
open OAI.NumberTheory.RankCircuits.EC (Geo)
open OAI.NumberTheory.HeckeWeil.AR
open scoped OAI.NumberTheory.HeckeWeil.AR.DualLen

namespace OAI.NumberTheory.BSD.C07.Window

variable {E : Geo} {J : Scope} {A : AC} [A.Tensor]
variable {F : BLex (widthChart E J) A} {α : Type} (w : Window F α)

structure Frame [LexRedAPI] (κ : Type) where
  width : α → κ → ℚ
  mono {a x} : w.fit a → w.Above a x → width a ≤ width x
  axis (i : J) : ∃ j,
    (∀ x, w.fit x → width x j = w.coord x i) ∧
    ∀ x y, w.fit x → w.fit y → AxisStep i (w.coord x) (w.coord y) →
      AxisStep j (width x) (width y)
  pkt : κ → Dyad → ℝ → w.Family
  cut : κ → Dyad → ℝ → F.gen.Cut
  lifts (j g d) : w.Liftable (pkt j g d)
  reads (j g d) : w.Reads (cut j g d) (pkt j g d)
  rank : ∃ r, ∀ x, w.fit x → (w.obj x).rank = r * widthProd (width x)
  primes : Set Nat.Primes
  env : PlaceEnv A primes
  good (P) : w.Q P → P.Good env.place
  span : α → κ → ℝ
  span_eq {x} : w.fit x → ∀ j, span x j = width x j
  law {x} : w.fit x → ∀ j, LocalPanel env (w.obj x) (span x j) (fun g d => pkt j g d x)
  comm {x} (hx : w.fit x) : Pairwise (fun i j => (law hx i).panel.Comm (law hx j).panel)

namespace Frame

variable [LexRedAPI] {w} {κ : Type} (f : w.Frame κ)

structure Fresh (a : α) (U : w.Family) (S : Set κ) : Prop where
  stable {x} (hx : w.Above a x) {j} : j ∈ S → (f.law hx.fit j).panel.Stable (U x)
  line {x} (hx : w.Above a x) (j : κ) :
    ∃ m b : ℝ, (j ∈ S → b = 0) ∧
      ∀ y, w.Above a y → AxisStep j (f.width x) (f.width y) →
        len (U y) = (f.width y j : ℝ) * m + b

variable {a : α} {U : w.Family} {S : Set κ}

theorem Fresh.rate {f : w.Frame κ} (h : f.Fresh a U S) : w.Rate a U := by
  intro x hx i
  obtain ⟨j,e,t⟩ := f.axis i
  obtain ⟨m,b,_,k⟩ := h.line hx j
  refine ⟨m,b,fun y hy s => ?_⟩
  rw [← e y hy.fit]
  exact k y hy (t x y hx.fit hy.fit s)

theorem fresh [Finite κ] (r : ℝ)
    (hl : ∀ x, w.Above a x → len (U x) = r * widthProd (f.width x))
    (hs : ∀ x (hx : w.Above a x) j, (f.law hx.fit j).panel.Stable (U x)) :
    f.Fresh a U Set.univ where
  stable hx _ _ := hs _ hx _
  line {x} _ j :=
    ⟨r * widthMinor (f.width x) j, 0, fun _ => rfl, fun y hy s => by
      rw [hl y hy, ← widthMinor_mul _ j, widthMinor_congr s, add_zero, ← mul_assoc,
        mul_comm _ (f.width y j : ℝ)]⟩

theorem fresh_top [Finite κ] : f.Fresh a (fun _ => ⊤) Set.univ := by
  obtain ⟨r,h⟩ := f.rank
  exact f.fresh r (fun x hx => DCut.len_top.trans (h x hx.fit))
    (fun _ _ _ => Panel.stable_top _)

theorem Fresh.add {f : w.Frame κ} (h : f.Fresh a U S) (ha : w.fit a)
    {j : κ} (hj : j ∈ S) (g : Dyad) {d : ℝ} (hd : d ≤ f.width a j) :
    f.Fresh a (fun x => U x ⊓ f.pkt j g d x) (S \ {j}) where
  stable hx _ hi :=
    (h.stable hx hi.1).inf (f.comm hx.fit hi.2 g d)
  line {x} hx i := by
    have pos y (hy : w.Above a y) : 0 < (f.width y j : ℝ) :=
      (f.law hy.fit j).pos.trans_eq (f.span_eq hy.fit j)
    have l y (hy : w.Above a y) :
        len (U y ⊓ f.pkt j g d y) = len (U y) * (max d 0 / f.width y j) := by
      refine ((h.stable hy hj).len_inf_pkt g d).trans ?_
      rw [LocalPanel.width, f.span_eq hy.fit, min_eq_right]
      exact (div_le_one (pos y hy)).mpr
        (max_le (hd.trans (Rat.cast_le.mpr (f.mono ha hy j))) (pos y hy).le)
    obtain ⟨m,b,hb,line⟩ := h.line hx i
    by_cases e : j = i
    · subst i
      refine ⟨0, m * max d 0, fun hi => (hi.2 rfl).elim, fun y hy s => ?_⟩
      rw [l y hy, line y hy s, hb hj, add_zero, mul_zero, zero_add,
        mul_comm _ m, mul_assoc, mul_div_cancel₀ _ (pos y hy).ne']
    · refine ⟨m * (max d 0 / f.width x j), b * (max d 0 / f.width x j),
        fun hi => by rw [hb hi.1, zero_mul], fun y hy s => ?_⟩
      rw [l y hy, line y hy s, s j e, add_mul, mul_assoc]

variable [Finite κ]

theorem fresh_pkt (ha : w.fit a) (j : κ) (g : Dyad) {d : ℝ} (hd : d ≤ f.width a j) :
    f.Fresh a (f.pkt j g d) (Set.univ \ {j}) := by
  simpa only [top_inf_eq] using f.fresh_top.add ha (Set.mem_univ j) g hd

variable [LexLength]

theorem single (ha : w.fit a) (j : κ) (g : Dyad) {d : ℝ} (hd : d ≤ f.width a j) :
    w.Shows a (f.cut j g d) (f.pkt j g d) :=
  (f.lifts j g d).shows (f.reads j g d) (f.fresh_pkt ha j g hd).rate

variable [LexJoin] {X : F.gen.Cut}

theorem add_packet (ha : w.fit a) (h : f.Fresh a U S) (hX : w.Shows a X U)
    {j : κ} (hj : j ∈ S) (g : Dyad) {d : ℝ} (hd : d ≤ f.width a j) :
    w.Shows a (X ⊔ f.cut j g d) (fun x => U x ⊓ f.pkt j g d x) :=
  hX.sup (f.single ha j g hd) (h.add ha hj g hd).rate
    (fun _ hx P hp => (f.law hx.fit j).point_inf (f.good P hp) (h.stable hx hj) g d)

theorem double (ha : w.fit a) {i j : κ} (hne : i ≠ j)
    (g g' : Dyad) {d d' : ℝ} (hd : d ≤ f.width a i) (hd' : d' ≤ f.width a j) :
    w.Shows a (f.cut i g d ⊔ f.cut j g' d') (fun x => f.pkt i g d x ⊓ f.pkt j g' d' x) :=
  f.add_packet ha (f.fresh_pkt ha i g hd) (f.single ha i g hd)
    ⟨Set.mem_univ j, hne.symm⟩ g' hd'

theorem rectangle (ha : w.fit a) (h : f.Fresh a U Set.univ) (hX : w.Shows a X U)
    {ι : Type} [Finite ι] {j : ι → κ} (hj : Function.Injective j)
    (g : ι → Dyad) {d : ι → ℝ} (hd : ∀ i, d i ≤ f.width a (j i)) :
    w.Shows a (X ⊔ ⨆ i, f.cut (j i) (g i) (d i))
      (fun x => U x ⊓ ⨅ i, f.pkt (j i) (g i) (d i) x) := by
  suffices ∀ (s : Finset ι) {S} {U : w.Family} {X}, f.Fresh a U S → w.Shows a X U →
      (∀ i ∈ s, j i ∈ S) →
      w.Shows a (X ⊔ ⨆ i ∈ s, f.cut (j i) (g i) (d i))
        (fun x => U x ⊓ ⨅ i ∈ s, f.pkt (j i) (g i) (d i) x) by
    let inst := Fintype.ofFinite ι
    simpa using this Finset.univ h hX (fun _ _ => Set.mem_univ _)
  classical
  intro s
  induction s using Finset.induction with
  | empty =>
    intro S U X h hX _
    simpa using hX
  | @insert i s hi ih =>
    intro S U X h hX hs
    have hi' := hs i (Finset.mem_insert_self ..)
    have hs' t (ht : t ∈ s) : j t ∈ S \ {j i} :=
      ⟨hs t (Finset.mem_insert_of_mem ht), hj.ne (ne_of_mem_of_not_mem ht hi)⟩
    simp only [Finset.iSup_insert, Finset.iInf_insert, ← sup_assoc, ← inf_assoc]
    exact ih (h.add ha hi' (g i) (hd i)) (f.add_packet ha h hX hi' (g i) (hd i)) hs'

end Frame
end OAI.NumberTheory.BSD.C07.Window
