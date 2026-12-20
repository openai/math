module
public import OAI.NumberTheory.EllipticRank.Bisq.Shims
public import OAI.NumberTheory.RankCircuits.Tunnel.Kiln

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Arena.Obj
open NSA Growth HX HX.Obj.Shim
set_option synthInstance.maxSize 4096

namespace Splinter

abbrev Address (n : ℕˢ) (a : ℤˢ) := HFin (n+1) ×ᵢ ZSeg a (a+width n)

variable {n : ℕˢ} {a : ℤˢ}

@[internal] def rank (i : Address n a) := hval (ifst i)

@[internal] def offset (i : Address n a) := ZSeg.val (isnd i)

@[internal] def Fits (i : Address n a) := offset i + width (rank i) ≤ a + width n

theorem spawn (r v) (hr : r ≤ n) (l : a ≤ v) (h : v + width r ≤ a + width n) :
    ∃ i : Address n a, Fits i ∧ rank i = r ∧ offset i = v := by
  standardize with hr l h
  have : (0:ℤ) ≤ 2^r := by positivity
  exact ⟨(⟨r, by omega⟩,⟨v,Finset.mem_Icc.mpr ⟨l,by omega⟩⟩), h,rfl,rfl⟩

variable {G g : Scale} {κ : HX.Sig G} {C : HX G κ}
variable {V : (C.views g).Obj} {p : V.Pt → Prop} {X : V.carrier.Flag}

def spot (V : (C.views g).Obj) (X : V.carrier.Flag) (r : ℕˢ) (v : ℤˢ) : V.Pt :=
  V.project (part X r v)
    ⟨1,by trop,(bounds X r v).mono (by trop) le_rfl⟩

theorem reads (r v) : V.Projects (part X r v) (spot V X r v) :=
  V.projects_project ..

theorem hot (K : Kiln p) (bake : ∀ t, p (V.flashFlag (X.cut t)))
    (integer : X.Integral) (height : g.Mod n)
    (ma : G.Mod a) (mw : G.Mod (width n)) :
    p (spot V X n a) := by
  have := G.small_hFin (n := n+1) (by rw [hnatCast_add,hnatCast_one]; trop [V.le])
  have := ZSeg.small a (a + width n) ma
    (by rw [show ((a + width n : ℤˢ):ℝˢ) = a+width n by standardize; push_cast; rfl]
        trop)
  obtain ⟨i,fi,r,o⟩ := spawn (n:=n) (a:=a) n a le_rfl le_rfl le_rfl
  have e0 (u : Address n a) : rank u ≤ n := by standardize; exact Nat.le_of_lt_succ u.1.isLt
  suffices h : p (spot V X (rank i) (offset i)) by rwa [r,o] at h
  refine K.stack (fun u => spot V X (rank u) (offset u)) rank Fits
    (by unfold spot; legal) (by legal) (by legal) ?_ ?_ i fi
  · intro u _
    have e := e0 u
    have : (0:ℝˢ) ≤ rank u ∧ (rank u : ℝˢ) ≤ n := by
      standardize with e; exact ⟨by positivity,by exact_mod_cast e⟩
    trop
  intro u fu
  rcases (show rank u = 0 ∨ ∃ r, rank u = r+1 by
      generalize rank u = k; standardize; cases k <;> simp) with z | ⟨r,z⟩
  · left
    rw [z]
    have q := reads (V:=V) (X:=X) 0 (offset u)
    rw [leaf X integer] at q
    rw [q.uniq (V.projects_flashFlag _)]
    exact bake _
  right
  have nr : r < rank u := by rw [z]; standardize; omega
  have l : a ≤ offset u := ZSeg.lo (isnd u)
  have h : offset u + width r + width r ≤ a + width n := by
    rw [add_assoc, show width r + width r = width (r+1) by standardize; rw [pow_succ]; ring,
      ← z]
    exact fu
  have j : offset u ≤ offset u + width r :=
    le_add_of_nonneg_right (by standardize; positivity)
  obtain ⟨v,fv,rv,ov⟩ := spawn r _ (nr.le.trans (e0 u)) (l.trans j) h
  obtain ⟨w,fw,rw',ow⟩ := spawn r _ (nr.le.trans (e0 u)) l
    ((add_le_add j le_rfl).trans h)
  refine ⟨w,v,1/2,fw,fv,rw'.trans_lt nr,rv.trans_lt nr,by rtrop,by rtrop,?_⟩
  rw [rv,rw',ow,ov,z]
  refine (reads ..).uniq ?_
  rw [step]
  exact (reads ..).seg (reads ..) (by rtrop)

theorem kiln (K : Kiln p) (bake : ∀ t, p (V.flashFlag (X.cut t)))
    (integer : X.Integral) (height : g.Mod n)
    (ma : G.Mod a) (mw : G.Mod (width n)) {δ : ℝˢ} (d : 0 ≤ δ) {m : G.Mod δ}
    (sa : g.Mod (δ*a)) (sw : g.Mod (δ*width n))
    (box : X.Within a (a + (width n : ℝˢ))) {x}
    (proj : V.Projects (X.scale δ m) x) : p x := by
  let A := g.res (δ*a)
  let W := g.res (δ*width n)
  rw [← openPart X n a box δ d m (m.mul mw) (m.mul ma)] at proj
  rw [proj.uniq (((reads ..).scale (a := W) (by rtrop) (m.mul mw)).shift
    (a := A) (by rtrop) (m.mul ma))]
  exact K.add (K.smul (hot K bake integer height ma mw) _) (K.const _)
