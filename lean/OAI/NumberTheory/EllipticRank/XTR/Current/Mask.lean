module
public import OAI.NumberTheory.EllipticRank.XTR.DAG.Gossip
public import OAI.NumberTheory.EllipticRank.XTR.Input

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Current
open NSA Growth Tally
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}
open HX HX.Obj ScaleSeq OAI.NumberTheory.EllipticRank.SAM

/-- Enforce exact dependence masks by wiring through them. -/
theorem route (go : Gossip V) {n : ℕˢ} (hn : n ≤ iterCap)
    {I : NSA.Obj.{0}} [Testable I] (m a b : ℕˢ → I → I) (X : I → V.Flag)
    (wx : ∀ i, (X (m 0 i)).Within 0 1) (mm : ∀ t i, m t (m t i) = m t i)
    {ε : G.R} (p : 0 < ε)
    (lm : Legal m := by legal) (la : Legal a := by legal) (lb : Legal b := by legal)
    (lx : Legal X := by legal) :
    ∃ Y : ℕˢ → I → V.Flag, Legal Y ∧ (∀ t i, (Y t i).Within 0 1) ∧
      (∀ i, Y 0 i = X (m 0 i)) ∧ (∀ t i, Y t (m t i) = Y t i) ∧
      ∀ t < n, ∀ i, (Y (t+1) i).d
        ((Y t (a t (m (t+1) i))).mid (Y t (b t (m (t+1) i)))) ≤ ε := by
  obtain ⟨Y,ly,wy,y0,h⟩ := go hn (fun t i => m t (a t i)) (fun t i => m t (b t i))
    (by legal) (by legal) (by legal) wx p
  exact ⟨fun t i => Y t (m t i), by legal, fun _ _ => wy _ _, fun i => by simp [y0,mm],
    fun t i => by simp [mm], fun t l i => h t l _⟩

abbrev Draw (n : ℕˢ) (J : NSA.Obj.{0}) := HFin n ⟶ᵢ J

variable {n : ℕˢ} {J : NSA.Obj.{0}}

@[internal] def peek [j : Nonempty J] (t : ℕˢ) (x : Draw n J) : J :=
  ★(if h : t < n then x ⟨t,h⟩ else Classical.choice j)

@[internal] def wipe [j : Nonempty J] (t : ℕˢ) (x : Draw n J) : Draw n J :=
  ★(fun i => if i.val < t then x i else Classical.choice j)

variable [Nonempty J]

@[simp] theorem wipe_idem (t) (x : Draw n J) : wipe t (wipe t x) = wipe t x := by
  standardize; funext; simp; omega

@[simp] theorem wipe_step (t) (x : Draw n J) : wipe t (wipe (t+1) x) = wipe t x := by
  standardize; funext; simp; grind

@[simp] theorem peek_step (t) (x : Draw n J) : peek t (wipe (t+1) x) = peek t x := by
  standardize; split <;> simp

theorem refresh [Testable J] [Testable (Draw n J)] {t} (l : t < n)
    (f : Draw n J → J → G.R) (h : ∀ x j, f (wipe t x) j = f x j)
    (lf : Legal f := by legal) :
    ravg (fun x => f x (peek t x)) = ravg (fun x => ravg (f x)) := by
  obtain ⟨i,e⟩ : ∃ i : HFin n, hval i = t := by standardize with l; exact ⟨⟨t,l⟩,rfl⟩
  subst t
  rw [ravg_put i _]
  congr 1; funext x; congr 1; funext j
  rw [← h]
  have a : peek (hval i) (put x i j) = j := by standardize; simp
  have b : wipe (hval i) (put x i j) = wipe (hval i) x := by
    standardize; funext u; by_cases e : u = i <;> simp [e]
  rw [a,b,h]
