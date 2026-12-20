module
public import OAI.NumberTheory.EllipticRank.SAM.Scorecard
public import OAI.NumberTheory.EllipticRank.SAM.Decouple

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.EllipticRank.SAM
open OAI.NumberTheory.RankCircuits NSA Growth Tally HX HX.Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : HX.Sig G} {C : HX G kx} {V : C.Obj}

open scoped Clock
open Keys Flag
variable {c : Clock G} {I D A : NSA.Obj.{0}} {X Z : C.Obj}
variable {m k : ℕˢ} [G.Small (HFin k)]

namespace Site

variable (s : Site c V)

abbrev PathSeed := Trail c.t s.J
abbrev Chip := s.PathSeed ×ᵢ c.Time
abbrev Book := Deck c.q s.Chip
abbrev Trip := s.Book ×ᵢ s.I

theorem book_slim : Slim c s.Book := by
  have t : Budget s.PathSeed ((c.q:ℝˢ)^2) :=
    (s.tiny.prod (tiny_bit c)).deck (by trop)
  exact (t.prod ((tiny_N c).mono (by trop))).deck (by trop)

theorem trip_slim : Slim c s.Trip := s.book_slim.prod s.slim

instance : Testable (Trail c.t s.J) := (s.slim_trail (by trop)).testable
instance : Testable (Deck c.t s.J) := deck_test s.tiny.slim (by trop)
instance : Testable s.Book := s.book_slim.testable

/-- Stack trial blocks per walk with fresh tremolos. Use reverse segments,
so in analysis we can walk from current vertex toward previous. -/
structure March (T : s.I ⟶ᵢ Choir I D m) where
  g : Net s.I s.Chip
  back (h) : g h = hsymm (walk s.p (ifst h) c.t)
  path : s.Trip ⟶ᵢ Setlist c.q I D m
  leg (w) (j) : path w j =
    tremolo (T (Path.route g (ifst w) (hval j+1) (isnd w))) (isnd (ifst w j))
  out : s.Trip ⟶ᵢ Choir I D (c.q*m)
  piled (w) : out w = stack (path w)

theorem march (T) : Nonempty (s.March (m:=m) (I:=I) (D:=D) T) := by
  obtain ⟨g,back⟩ : ∃ g : Net s.I s.Chip, ∀ h, g h = hsymm (walk s.p (ifst h) c.t) := by
    standardize; exact ⟨_,fun _ => rfl⟩
  obtain ⟨path,leg⟩ : ∃ path : s.Trip ⟶ᵢ Setlist c.q I D m, ∀ w j,
      path w j = tremolo (T (Path.route g (ifst w) (hval j+1) (isnd w))) (isnd (ifst w j)) := by
    standardize; exact ⟨_,fun _ _ => rfl⟩
  obtain ⟨out,piled⟩ : ∃ out : s.Trip ⟶ᵢ Choir I D (c.q*m), ∀ w, out w = stack (path w) := by
    standardize; exact ⟨_,fun _ => rfl⟩
  exact ⟨⟨g,back,path,leg,out,piled⟩⟩

namespace March

variable {s} {T : s.I ⟶ᵢ Choir I D m} (μ : s.March T)
variable (j : HFin c.q)

def anchor (x : s.Book) (v : s.I) : s.Trip :=
  ipair x (hsymm (Path.route μ.g x (hval j)) v)

def view (x : s.Book) (v : s.I) (y : s.PathSeed) (z : c.Time) : s.Trip :=
  μ.anchor j (Deck.write x (hval j) (ipair y z)) (walk s.p y c.t v)

@[legal] theorem legal_anchor : Legal μ.anchor := by unfold anchor; legal
@[legal] theorem legal_view : Legal μ.view := by unfold view; legal

/-- Uniform generation from current vertex v (see `here` and `earlier`
for dependence). -/
theorem refresh (f : s.Trip → G.R) (lf : Legal f := by legal) :
    ravg f = ravg fun x => ravg fun v => ravg fun y => ravg fun z => f (μ.view j x v y z) := by
  rw [ravg_pair _,Deck.refresh (hval j) _]
  focus_sum; intro x
  rw [ravg_pair _,ravg_swap (I:=s.I) _]
  focus_sum; intro y
  rw [ravg_swap (I:=s.I) _]
  focus_sum; intro z
  unfold view anchor
  rw [ravg_equiv (walk ..) (fun v => f (ipair _ (hsymm _ v))),
      ravg_equiv (hsymm _) (fun v => f (ipair _ v))]

variable (x : s.Book) (v : s.I) (y : s.PathSeed) (z : c.Time)

theorem here : μ.path (μ.view j x v y z) j = tremolo (T v) z := by
  rw [leg]
  simp only [view,anchor,ifst_ipair,isnd_ipair]
  rw [Path.route_write _ _ _ _ le_rfl,
    Path.route_step _ _ _ (by standardize; omega), happly_symm_apply,
    back, ifst_ipair, hsymm_apply_apply]
  congr 1; standardize; simp

theorem earlier (i : HFin c.q) (h : hval i < hval j) :
    μ.path (μ.view j x v y z) i = μ.path (μ.anchor j x (walk s.p y c.t v)) i := by
  rw [leg,leg]
  simp only [view,anchor,ifst_ipair,isnd_ipair]
  rw [Path.route_write _ _ _ _ le_rfl, Path.route_write _ _ _ _ (by standardize with h; omega)]
  congr 1; standardize with h; simp [h.ne]

variable [G.Small (HFin c.q)] [G.Small (HFin (c.q*m))] [c.Fast]

variable [G.Small (HFin m)]
/-- Payout for stack: decouple tip against returned flag computed
from endpoint at previous position; pay stock evolution via `tip_covers`. -/
theorem cue (r : Rig I D c X Z) (p : ℝˢ) (l : 0 ≤ p) (u : p ≤ 1)
    (len : k < c.M) (vol : V.dim ≼ₐ[c.d] 1) (embed : Embeds (Stage X k) V)
    (b : G.R) (pay : Cue r k T p b) :
    Cue r k μ.out p (G.res c.q * b) := by
  have size := embed.vol vol
  apply tally l u (by trop) r μ.path _ μ.piled
  intro U h j i
  rw [μ.refresh j _]
  focus_sum; intro x
  let W v := r.pool U (hval j) (μ.path (μ.anchor j x v))
  have stable (v) : (r.u.pack k).Stable (W v) := r.pool_stable _ _ h _
  let F v := strum c (left X i ⊓ W v).flag
  have oak (v) : (r.u.pack k).Oak (F v) :=
    Beat.strum_oak ((r.u.stable_left i).inf (stable v)).oak

  have d := decouple s.p (s.expands.base embed) size F (by unfold F W; legal)
    (fun v => (oak v).within)
    (fun v => r.tip p i (T v)) (by legal) (fun v => r.tip_mid p i (T v))
    (by trop only [size]) (fun v => r.tip_lip p i (T v)) b
    (fun H w inv => pay.tip i ⟨w,fun a => inv _ (fun v => (oak v).via a)⟩)
  apply AlmostLE.trans _ d
  focus_sum; intro v
  focus_sum; intro y
  apply AlmostLE.trans _ (r.tip_covers p i len size _ (stable (walk s.p y c.t v)) (T v))
  focus_sum; intro z
  rw [r.pool_step, r.pool_congr U (μ.earlier j x v y z), μ.here]
  exact AlmostLE.of_le le_rfl

end March
end Site
end OAI.NumberTheory.EllipticRank.SAM
