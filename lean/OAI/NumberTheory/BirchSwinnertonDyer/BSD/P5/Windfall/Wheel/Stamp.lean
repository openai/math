module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Wheel.Match
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Wheel.Clock

/-! # Constant coordinate operations at the finite pins -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Wheel

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory Limits P2 P3 P4 SharedCat Haul
open scoped SharedCat.Cut

variable {R : Realization} [R.World] {ℓ : Nat.Primes} {I : Type} [Finite I] [LinearOrder I]
variable {S : Sense R ℓ I} {ps : List (Cut (STw ℓ I))}
variable {x y : I}
variable {qs : List (Cut (STw ℓ I))}
variable {d : Cut (STw ℓ I)} {u v : Wrd I} {o : WOp u v} {z : Sat (S.slot u ps) (S.slot v ps) 0}

lemma Quote.res (h : Quote o z d) (r : S.Restr ps qs) :
    Quote o (z.descend (r _) (r _)) d where
  admits := h.admits.res r
  le := h.le
  unit := h.unit.res (r _)
  eq := by rw [← Sat.descend_relax,h.eq,Sat.descend_relax,h.admits.descend r]

lemma Quote.eq_of {K T} (h : Quote o z d) (ok : S.Accurate K ps T) (fit : ∀ k ∈ o.keys, K k)
    {z' : Sat (S.slot u ps) (S.slot v ps) 0} {M} (s : S.Shows K z' M)
    (e : ∀ g, T g → o.testMat ℓ S.n g = M g) :
    z = z' := by
  have eq : z.relax d.2 = z'.relax d.2 := by
    rw [h.eq]
    exact ok.eq ((h.admits.shows fit).relax _) (s.relax _) e
  ext a b h' : 1
  let i : b ⟶ b + d.val := homOfLE (le_add_of_nonneg_right d.2)
  have := h.unit.reg.mono_map i le_rfl
  rw [← cancel_mono ((S.slot v ps).map i),z.post,z'.post]
  exact Sat.ext_iff.mp eq _ _ (add_le_add_left (by simpa using h') _)

variable {p : Nat.Primes}

/-- Only global operations and étale-coordinate changes on the two endpoints. -/
def Ink (p : Nat.Primes) (x y : I) (k : WKey I) : Prop :=
  k = .glob ∨ ∃ j ∈ ({x,y} : Set I), k = .pin j (.finite (ratPlace p)) 0

omit [Finite I] [LinearOrder I] in
lemma fits {s e} {k : WKey I} (hk : Ink p x y k) :
    (Ratio.board x y p s e).Fits k := by
  rcases hk with rfl | ⟨j,hj,rfl⟩
  · exact .glob
  simp at hj
  rcases hj with hj|hj <;> subst j
  · exact .pin (q:=Ratio.pp p s) (by simp)
  · exact .leaf (r:=x) (e:=e) (q:=Ratio.pp p s) (by simp) (by simp)

lemma letterpress {s e} (l : Ratio.Lit S ps x y p s e)
    {j} (hj : j ∈ ({x,y} : Set I)) (hu : u.axes ⊆ {j}) (hv : v.axes ⊆ {j})
    (M : S.TestMatrix u v) :
    ∃ z : Sat (S.slot u ps) (S.slot v ps) 0, S.Shows (Ink p x y) z (fun _ => M) := by
  let m := M.map (fun a => (a.val : ℤ))
  let a : WAtom u v := {
    key := .pin j (.finite (ratPlace p)) 0
    fee := []
    mat _ _ := m.castInt _
  }
  let o := WOp.atom a
  have fit : ∀ k ∈ o.keys, Ink p x y k := by
    simp [o]
    exact .inr ⟨_,hj,rfl⟩
  have av : o.AvailAt ℓ := WOp.pin_availAt
    ⟨by simp [WAtom.WF,a],by simpa [a] using Ratio.away l.prime,
      fun _ => continuous_const,by intros; rfl⟩ rfl le_rfl hu hv
  have heard : o.Heard S ps :=
    ⟨av.ready S, fun k hk => S.listens_board l.wf l.restr (fits (fit k hk))⟩
  have test : o.testMat ℓ S.n = fun _ => M := by
    ext
    simp [o,a,m,WAtom.testMat]
  rw [← test]
  have cost : STw.ofTT ℓ o.cost ≤ 0 := by simp [o,a,WAtom.cost]
  exact ⟨_,(heard.shows fit).relax cost⟩

def Prints (p : Nat.Primes) (x y : I)
    (z : Sat (S.slot u ps) (S.slot v ps) 0) (M : S.TestMatrix u v) : Prop :=
  S.Shows (Ink p x y) z (fun _ => M)

lemma Quote.prints (h : Quote o z d) {s e} (l : Ratio.Lit S ps x y p s e)
    {i j} (hi : i ∈ ({x,y} : Set I)) (hu : u.axes ⊆ {i})
    (hj : j ∈ ({x,y} : Set I)) (hv : v.axes ⊆ {j})
    (fit : ∀ k ∈ o.keys, (Ratio.board x y p s e).Fits k)
    {M} (test : ∀ g, (Ratio.board x y p s e).Labels g → o.testMat ℓ S.n g = M) :
    Prints p x y z M := by
  let a : Wrd I := .base u.ι
  obtain ⟨f,hf⟩ := letterpress (v:=a) l hi hu (by simp [a]) 1
  obtain ⟨g,hg⟩ := letterpress (u:=a) l hj (by simp [a]) hv M
  have p : S.Shows (Ink p x y) (seq f g) (fun _ => M) := by
    simpa using (hf.comp hg).relax (zero_add _).le
  rw [h.eq_of l.acc fit (p.mono fun _ => fits) test]
  exact p

variable {w : Wrd I} {z' : Sat (S.slot v ps) (S.slot w ps) 0}

lemma Prints.seq {M N} (h : Prints p x y z M) (h' : Prints p x y z' N) :
    Prints p x y (seq z z') (N * M) :=
  (Sense.Shows.comp h h').relax (zero_add _).le

lemma Prints.zero {s e} {M} (h : Prints p x y z M) (l : Ratio.Lit S ps x y p s e)
    (hz : M = 0) : z = 0 :=
  l.acc.zero (Sense.Shows.mono h fun _ => fits) fun _ _ => hz

lemma Prints.ringOut {z : Sat (S.slot u ps) (S.slot u ps) 0}
    {M} (h : Prints p x y z M) (a : List ℤ) : Prints p x y (ringOut z a) (hval M a) := by
  induction a with
  | nil => exact Sense.Shows.zero
  | cons _ _ ih => exact (Sense.Shows.id.zsmul _).add (h.seq ih)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Wheel
