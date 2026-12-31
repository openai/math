module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Bridge.Play.Socket
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Bridge.RibbonDeath
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Brokers

/-!
# Costs from Brokers and detection

These two inputs to Crackle concern passage through a root
change, and sibling gluing respectively. They require only small
fixed powers of the Room amplitude.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP

open Studio
open scoped DC


open Cello Function

namespace Bridge.Play

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K]
variable {E : Point} {W : Nominal E.R} {B : Album W} {F : Coef → Fabric E.R (Paint K)}
variable {A : Affix F B} {M : Coef} {α : Dye M}
variable {b : ℕ → ℝ} {S : Finset VPlace} {h : ℝ}

variable (p : Play A α b S h)
variable {I J : Finset ℕ} {r : ℕ} {d e : ℝ} {w v u : Windows}

lemma dp_eq (d) : p.dp d = blanket S d := by
  ext z
  rw [blanket_apply]
  split
  · exact p.at_s d z ‹_›
  · exact p.here d z ‹_›

structure Trace (L P : ℝ) (k : ℕ) (t : ℝ) : Prop where
  heat {X : Fan} (c : X.Cut) (sh : X.Short h)
    (boxed : Boxed (X.win c.i) L)
    (u : Jet k P c.u) (v : Jet k P c.v) (w : Jet k P c.w) :
    ∃ g, Here S g ∧ (∀ z, g z ≤ t) ∧ c.Fuse (F M) g
  flight {I J : Finset ℕ} {r s : ℕ} {hr : r ∈ I} {hs : s ∈ J} {w u : Windows}
    (ne : r ≠ s)
    (l : fan hs u ≤ fan hr w)
    (g : (⟨b,h,L,k,P⟩ : Cello.Test).Good J s u)
    {lag d e : ℝ} (he : 0 ≤ e)
    (guard : (⟨b,h,L,k,P⟩ : Cello.Test).Guard r u lag d e t) :
    ∃ f : p.zone (fan hr w) d ⟶d p.zone (fan hs u) e, p.Passage l f

private lemma short {L k P} {hr : r ∈ I} (g : (⟨b,h,L,k,P⟩ : Cello.Test).Good I r w) :
    (fan hr w).Short h := fun _ i => (g.win _ i).short

variable (A α) in
private def production {X Y : Fan} (l : X ≤ Y) (y x : Holes) :=
  ∃ f : Hold (F M) (Y.cut K) Y.root y ⟶d Hold (F M) (X.cut K) X.root x,
    (port A M Y).Fits (port A M X) (A.shift α (Fan.test_mono l)) f ∧
    ∀ v, (port A M Y).raft.Moves (port A M X).raft (A.shift α (Fan.test_mono l))
      v (y v) (x v)

lemma traces (bk : A.Brokers) (l : Lights (F M)) {L} (hL : 1 ≤ L) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ P : ℝ, 1 ≤ P → ∀ k, 1 ≤ k → ∀ t, C*P^3 ≤ t → p.Trace L P k t := by
  obtain ⟨D,hD,broker⟩ := bk.buys p.s p.ha hL
  obtain ⟨C,hC,fuel⟩ := l.fuel p.s L hL
  refine ⟨max C D,le_max_of_le_left hC,fun P hP k hk t ht => ⟨?_,?_⟩⟩
  · intro X c sh box u v w
    obtain ⟨g,s,bd,f⟩ := fuel.heat P hP c sh box (u.lower hk) (v.lower hk) (w.lower hk)
    exact ⟨g,s,fun z => (bd z).trans
      ((mul_le_mul (le_max_left ..) (le_self_pow₀ hP (by decide : 3 ≠ 0))
        (by positivity) (by positivity)).trans ht), f⟩
  · intro I J r s hr hs w u ne hxy good lag d e he guard
    have leaf := good.win r (Finset.mem_erase.mpr ⟨ne,hxy.1 hr⟩)
    suffices g : production A α hxy (p.dp d) (p.dp e) from
      let ⟨f,a,b⟩ := g; ⟨f,a,b,bk.kill p.ha.toAction _⟩
    rw [p.dp_eq,p.dp_eq]
    exact broker hP hxy (short good) (Ne.symm ne) (fun z => le_of_abs_le (leaf.jet.abs z))
      guard.tiny (fun z hz => ⟨guard.low z hz,leaf.range z hz⟩) he (by
        rw [one_div,add_comm (-lag), ← sub_eq_add_neg]
        exact (add_le_add le_rfl ((mul_le_mul_of_nonneg_right (le_max_right _ _)
          (by positivity)).trans ht)).trans guard.depth)

variable {p} {L P t : ℝ} {k : ℕ}

lemma Trace.range (g : p.Trace L P k t)
    {X : Fan} (c : X.Cut) (sh : X.Short h)
    (boxed : Boxed (X.win c.i) L)
    (u : Jet k P c.u) (v : Jet k P c.v) (w : Jet k P c.w)
    (cold : Subsingleton ((p.zone c.m (d+t)).cycles 0))
    (x : B.p S M X)
    (l : B.send S α c.l_le x ∈ (B.pour S M c.l (p.dp (d+t))).range)
    (r : B.send S α c.r_le x ∈ (B.pour S M c.r (p.dp (d+t))).range) :
    x ∈ (B.pour S M X (p.dp d)).range := by
  obtain ⟨a,s,bd,f⟩ := g.heat c sh boxed u v w
  refine p.cred.fuse_range f p.s p.ha p.L.toOperates sh s _ _ ?_ (p.here _) cold x l r
  intro z
  by_cases hz : z ∈ S <;> simp [p.dp_eq,hz]
  · linarith [bd z]
  · simp [s z hz]

private lemma snap_here {hr : r ∈ I} (l : fan hr w ≤ fan hr v)
    (a : (fan hr w).Short h) (b : (fan hr v).Short h) (x) :
    B.send S α l (p.snap (fan hr v) x) = p.snap (fan hr w) x :=
  (p.send_snap l a b x).trans (congrArg _ (p.sys.res_self x))

lemma Trace.detect (g : p.Trace L P k t) (nt : 0 ≤ t)
    (cold : ∀ {I : Finset ℕ} {r : ℕ} (hr : r ∈ I) {w} (_ : (⟨b,h,L,k,P⟩ : Cello.Test).Good I r w),
      ∀ {d}, t ≤ d → Subsingleton ((p.zone (fan hr w) d).cycles 0))
    (hr : r ∈ I) (good : (⟨b,h,L,k,P⟩ : Cello.Test).Good I r w)
    {i} (hi : i ∈ I.erase r) {a z m : Win} (sp : (w i).Split a z m)
    (ha : (⟨b,h,L,k,P⟩ : Cello.Test).Small a)
    (hz : (⟨b,h,L,k,P⟩ : Cello.Test).Small z)
    (hm : (⟨b,h,L,k,P⟩ : Cello.Test).Small m)
    (hd : t ≤ d) :
    p.scope.ky hr (Function.update w i a) (↑(d+t)) ⊓
      p.scope.ky hr (Function.update w i z) (↑(d+t)) ≤ p.scope.ky hr w d := by
  have sh := short (hr:=hr) good
  let c : (fan hr w).Cut := ⟨i,hi,a,z,m,sp⟩
  rintro x ⟨u,v⟩
  refine g.range c sh (good.win i hi).range ha.jet hz.jet hm.jet ?_
    (p.snap (fan hr w) x) ?_ ?_
  · refine cold hr (w:=Function.update w i m) ⟨good.toFace,fun j hj => ?_⟩ (by linarith)
    obtain rfl|ne := eq_or_ne j i
    · simpa using hm
    · simpa [ne] using good.win j hj
  · erw [snap_here (w:=Function.update w i a) c.l_le (c.short_l sh) sh]
    exact u
  · erw [snap_here (w:=Function.update w i z) c.r_le (c.short_r sh) sh]
    exact v

lemma Trace.death (g : p.Trace L P k t) (tr : (F M).Triangles)
    {s} (hr : r ∈ I) (hs : s ∈ J) (ne : r ≠ s)
    (hu : (⟨b,h,L,k,P⟩ : Cello.Test).Good J s u)
    (path : fan hs u ≤ fan hr w)
    (he : 0 ≤ e)
    {lag} (guard : (⟨b,h,L,k,P⟩ : Cello.Test).Guard r u lag d e t)
    {k' : Set (Paint K)}
    (soc : p.Socket hr w v d ⟨k',p.pitch (fan hr w) d -
      pricks r (I.erase r) (fun i => (v i).run K)⟩)
    (x : ambient p.sys I)
    (hx : x ∈ p.scope.ky hr w d ∨
      (x ∈ p.scope.dark hr w v d ∧ SplitPath I r v s u)) :
    rp p.sys path.1 x ∈ p.scope.ky hs u e := by
  obtain ⟨f,h⟩ := g.flight ne path hu he guard
  rw [p.ky]
  rcases hx with quiet|⟨dark,split⟩
  · rw [← h.read (short hu) soc.short, (p.ky ..).mp quiet,map_zero]
  · exact h.death (short hu) soc.short
      (Lethal.death_guard tr (Y:=fan hr w) path.1 ne split)
      soc.inc x ((soc.image x).mp dark)

end Bridge.Play

end OAI.NumberTheory.Langlands.BlochKato.TP.CMP
