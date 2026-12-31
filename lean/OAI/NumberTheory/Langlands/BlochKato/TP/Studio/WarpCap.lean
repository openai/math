module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CapLimit
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Warp
import OAI.NumberTheory.Langlands.BlochKato.TP.DC.Nest

/-!
# Caps with coefficients

* Concentration criterion for a single cap.
* Warp.cap: the completion in coefficient towers,
  with the expected DC chain homs for cap incidences.
* Flatness on panes implies flatness on the cap.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open Function DC Local

variable {R D : Type} [Ring R] [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
  {S T : List (ℝ →+o D)} {K L : Set D} {a b : D}

namespace Fabric
variable (F : Fabric R D) (S K) (d : D)

private def capSeq : Nest (F.cap S K d) where
  X n := F.slot (panes S K n) d
  down n := (F.panesTo S K d (Nat.cast_nonneg n) (Nat.cast_le.mpr n.le_succ)).map
  ev n := F.capEval S K d n (Nat.cast_nonneg n)
  down_ev n := F.capEval_short S K d (Nat.cast_nonneg n) (Nat.cast_le.mpr n.le_succ)
  sep h := F.cap_ext_cofinal S K d fun t _ ↦
    ⟨_, Nat.cast_nonneg ⌈t⌉₊, Nat.le_ceil t, h _⟩
  full y hy := by
    have h : ∀ {n m : ℕ} (i : n ≤ m),
        (F.panesTo S K d (Nat.cast_nonneg n) (Nat.cast_le.mpr i)).map.f (y m) = y n := by
      intro n m i
      induction m, i using Nat.le_induction with
      | base => exact To.map_self ..
      | succ m i ih =>
        rw [← To.map_trans (F.panesTo S K d (Nat.cast_nonneg m) (Nat.cast_le.mpr m.le_succ))
          (F.panesTo S K d (Nat.cast_nonneg n) (Nat.cast_le.mpr i)), hy, ih]
    exact ⟨F.capMkNat S K d y h, fun n ↦ F.capEval_mkNat _ _ _ _ _ n _⟩
  epi n := To.same_surj _

theorem van_cap (i : ℤ) (h : ∀ t, 0 ≤ t → (F.slot (panes S K t) d).Van i)
    (hc : ∀ {s t} (hs : 0 ≤ s) (k : s ≤ t),
      Surjective ((F.panesTo S K d hs k).map.cycles (i - 1))) :
    (F.cap S K d).Van i :=
  (F.capSeq S K d).van i (fun n ↦ h _ (Nat.cast_nonneg n))
    (fun n ↦ hc (Nat.cast_nonneg n) (Nat.cast_le.mpr n.le_succ))

theorem concentrated_cap
    (h : ∀ t, 0 ≤ t → ∀ i, i ≠ 0 → (F.slot (panes S K t) d).Van i)
    (hc : ∀ {s t} (hs : 0 ≤ s) (k : s ≤ t),
      Surjective ((F.panesTo S K d hs k).map.cycles 0)) :
    ∀ i, i ≠ 0 → (F.cap S K d).Van i :=
  (F.capSeq S K d).concentrated (fun n ↦ h _ (Nat.cast_nonneg n))
    (fun n ↦ hc (Nat.cast_nonneg n) (Nat.cast_le.mpr n.le_succ))

end Fabric

namespace Warp

open scoped LiftChain

variable (X : Warp R D) (S K) (d : D)

@[instance_reducible] def cap : LiftChain R where
  X n := (X.F n).cap S K d
  down {m n} h := (X.F m).capLift S K d (fun t ht ↦
    ((X.goes h).map _ _).comp ((X.F n).capEval S K d t ht)) (by
      intro s t hs k x
      simp only [Hom.comp_f, LinearMap.comp_apply]
      rw [← (X.goes h).map_to ((X.F n).panesTo S K d hs k), Fabric.capEval_short _ _ _ _ hs k])
  down_self n x := (X.F n).cap_ext _ _ _ fun t _ ↦ (X.slot (panes S K t) d).down_self _ _
  down_down h k x := (X.F _).cap_ext _ _ _ fun t _ ↦ (X.slot (panes S K t) d).down_down h k _

theorem capEval_down {m n} (h : m ≤ n) (t : ℝ) (ht : 0 ≤ t) (x : (X.F n).cap S K d) :
    ((X.F m).capEval S K d t ht).f (((X.cap S K d).down h).f x)
      = ((X.goes h).map _ d).f (((X.F n).capEval S K d t ht).f x) := rfl

def capEval (t : ℝ) (ht : 0 ≤ t) : X.cap S K d ⟶l X.slot (panes S K t) d where
  f n := (X.F n).capEval S K d t ht
  down_f _ _ := rfl

def slotCap : X.slot K d ⟶l X.cap S K d where
  f n := (X.F n).slotCap S K d
  down_f {m n} h x := by
    change ((X.cap S K d).down h).f ((X.F n).slotCap _ _ _ |>.f x) =
      ((X.F m).slotCap S K d).f (((X.goes h).map _ _).f x)
    apply (X.F m).cap_ext
    intro t ht
    rw [capEval_down, Fabric.capEval_slot, Fabric.capEval_slot, (X.goes h).map_res]

variable {S K d}

theorem map_cap_down {m n} (h : m ≤ n)
    (i : (X.F n).CapTo S K a T L b) (j : (X.F m).CapTo S K a T L b)
    (x : (X.F n).cap S K a) :
    j.map.f (((X.cap S K a).down h).f x) = ((X.cap T L b).down h).f (i.map.f x) := by
  apply (X.F m).cap_ext
  intro t ht
  obtain ⟨r, hr, k⟩ := i.step t ht
  obtain ⟨s, hs, l⟩ := j.step t ht
  have k' := ((X.F n).panesTo S K a hr (le_max_left _ s)).trans k
  have l' := ((X.F m).panesTo S K a hs (le_max_right r _)).trans l
  have hm := hr.trans (le_max_left _ s)
  rw [j.eval_map hm ht l', capEval_down, capEval_down, i.eval_map hm ht k']
  exact ((X.goes h).map_to k' l' _).symm

def capMap (i : ∀ n, (X.F n).CapTo S K a T L b) : X.cap S K a ⟶l X.cap T L b where
  f n := (i n).map
  down_f h x := (X.map_cap_down h _ _ x).symm

def capUp (S K) (h : a ≤ b) := X.capMap (fun n ↦ (X.F n).capUpTo S K h)

def capRes (S) (h : K ⊆ L) (d) := X.capMap (fun n ↦ (X.F n).capResTo S h d)

theorem flat_cap {p : ℕ} (h : ∀ t, 0 ≤ t → (X.slot (panes S K t) d).Flat p) :
    (X.cap S K d).Flat p := by
  -- Lift coefficient-up by naturality at each window.
  let f (n k : ℕ) : (X.F n).cap S K d ⟶d (X.F (n + k)).cap S K d :=
    (X.F _).capLift S K d (fun t ht ↦
      ((h t ht).up n k).comp ((X.F n).capEval S K d t ht)) (by
        intro s t hs i x
        simp only [Hom.comp_f, LinearMap.comp_apply]
        rw [← (X.F n).capEval_short S K d hs i]
        let m := X.to (fun j ↦ (X.F j).panesTo S K d hs i)
        exact (m.all.respects (h t (hs.trans i)) (h s hs)).up n k _)
  let byF n k : Fabric.CapBy (f n k) :=
    ⟨fun t ht ↦ (h t ht).up n k, fun _ _ _ ↦ rfl⟩
  have ses n k : SES (f n k).f ((X.cap S K d).down (Nat.le_add_left k n)).f := by
    let second : (X.F (n + k)).cap S K d ⟶d (X.F k).cap S K d :=
      (X.cap S K d).down (Nat.le_add_left k n)
    let byG : Fabric.CapBy second :=
      ⟨fun _ _ ↦ (X.goes (Nat.le_add_left k n)).map _ _, fun _ _ _ ↦ rfl⟩
    exact (byF n k).ses_of_ses byG (fun t ht ↦ (h t ht).up_SES n k)
  constructor
  · exact ⟨{
      u n := (f n 1).f
      inj n := (ses n 1).inj
      exact n := (ses n 1).ex
      u_down n x := by
        change (f n 1).f (((X.cap S K d).down (Nat.le_succ n)).f x) = p • _
        apply (X.F (n + 1)).cap_ext
        intro t ht
        rw [(byF n 1).eval, X.capEval_down, map_nsmul]
        simpa only [pow_one] using! (h t ht).up_down n 1 (((X.F _).capEval S K d t ht).f x)
    }⟩
  · intro m n k
    obtain ⟨r, rfl⟩ : ∃ r, n = r + m := ⟨n - m, by omega⟩
    exact (ses r m).surj

variable {X}

theorem Flat.cap {p : ℕ} (h : X.Flat p)
    (fin : K.Finite) (reg : ∀ n t, 0 ≤ t → (X.F n).Reg (panes S K t)) (d) :
    (X.cap S K d).Flat p := by
  apply X.flat_cap
  intro t ht
  apply h.slot _ (fun n ↦ reg n t ht)
  clear reg
  induction S with
  | nil => exact fin
  | cons _ _ ih => exact ih.insert _

end Warp

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
