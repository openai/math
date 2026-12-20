module
public import OAI.NumberTheory.EllipticRank.Gate.Trip.Direct
public import OAI.NumberTheory.EllipticRank.Gate.Wave.Festival

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

open Gems Apex

open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Test)
open LEX LEX.Env LEX.Env.Trace
open ANG hiding tap
open Wind hiding Chart
open scoped Classical

open Theater Frame

open OAI.NumberTheory.RankCircuits.Spectrum

open IPC
namespace Script.Play
variable {t : Script} {r : Shard} (q : Play t r)

open Arrow Housing

abbrev Names (t : Script) (r : Shard) := aln (t.S r) t.Mark

abbrev rename (t : Script) (r : Shard) : Rename (Names t r) (t.cat r).Sym where
  slot m := .key (.mark m)
  alphabet _ := .refl _

abbrev marks (c : Ctx (Names t r)) := (rename t r).ctx c

abbrev Casts (c : Ctx (Names t r)) := (t.lab r).Roster (q.cast.cues (marks c))
abbrev roleSeat (a) := q.Seat (.key (.mark a))
abbrev part (a) (x : q.roleSeat a) : t.Ω r → (t.Pair r).Label :=
  q.issue (.key (.mark a)) x

def line (c : Ctx (Names t r)) (z : q.Casts c) : t.Ω r → c.Ω :=
  fun u => c.symbols.symm fun i => q.part (c.slot i) (z.seat i) u

/-- Setting for gate estimates. Entropy queries on marks come from
issues on fresh seats, mic still live and nearly full. -/
structure Chorus (p : t.Price r) (F : t.Frame r) : Prop where
  live : F.τ.Live F.deck (horn t r).sym
  rich : (t.lab r).rate (t.pump r) ≤ F.τ.H F.deck (horn t r).sym + t.I.H * t.leak
  ent (c : Ctx (Names t r)) (len : c.size ≤ t.I.M^5)
    (z : q.Casts c) (d : Disjoint F.τ.roots z.roots) {A : Type} (f : c.Ω → A) :
    (t.lyr r p).ent c f = Hw F.τ F.deck z.roots (f ∘ q.line c z)

variable {F : t.Frame r}

lemma part_live (l : F.τ.Live F.deck (horn t r).sym)
    (a) (x : q.roleSeat a) {s} (j : x.root ∈ s) :
    Lw F.τ F.deck s (q.part a x) :=
  (q.issue_live _ x _).trans ((right_Lw (L₀_mem _ j)).add
    ((left_Lw (Knows.le ((horn t r).to_root _) |>.trans l))))

variable (c : Ctx (Names t r)) (z : q.Casts c)

abbrev startRead : Exact (t.Ω r) :=
  ∑ i, tap (q.part (c.slot i) (z.seat i))

lemma read_reveal :
    (((t.read r).ctx c).reveals 0).pull (q.line c z) = q.startRead c z := by
  rw [Ctx.reveals,Test.sum_pull]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Test.exact_pull]
  exact congrArg (Test.exact 0) (funext fun u =>
    congrFun (c.symbols.apply_symm_apply (fun j => q.part (c.slot j) (z.seat j) u)) i)

lemma wings_to : rootsTest z.roots 0 ≤ q.startRead c z := by
  refine (z.to_roots _).trans (Test.exact_le.mpr fun u v e => funext fun i => ?_)
  obtain ⟨g,h⟩ := q.issue_raw (.key (.mark (c.slot i))) (z.seat i)
  change (z.seat i).sym u = (z.seat i).sym v
  rw [h]
  exact congrArg g (e.eq (Test.le_sum (T := fun i => tap (q.part (c.slot i) (z.seat i))) (Finset.mem_univ i)))

lemma wings_price {A : Type} (f : c.Ω → A)
    (l : F.τ.Live F.deck (horn t r).sym) (s : F.deck.stamp 0 = F.deck)
    (d : Disjoint F.τ.roots z.roots) :
    Hw F.τ F.deck z.roots (f ∘ q.line c z) =
      (F.τ.enlarge z.roots).p (F.deck +
        ((((t.read r).ctx c).reveals 0) + Test.exact 1 f : Exact c.Ω).pull (q.line c z)) := by
  have j (i) := q.part_live l (c.slot i) (z.seat i) (z.mem i)
  have live : Lw F.τ F.deck z.roots (q.line c z) :=
    (Live.pi (f := fun u i => q.part (c.slot i) (z.seat i) u) j).map _
  let τ := F.τ.enlarge z.roots
  have a : τ.Knows (F.deck + q.startRead c z) (wings F.deck z.roots) :=
    .add (.le Test.fst_le) (.sum (fun _ _ => j _))
  have b := Knows.le (τ := τ) (add_le_add (le_refl F.deck) (q.wings_to c z))
  have g := good_wings F.good d
  refine (H_congr g (g.transfer a b) (live.map f) b a).trans ?_
  rw [H,Test.add_stamp,s,
    (show (q.startRead c z).stamp 0 = q.startRead c z by simp [startRead,tap])]
  rw [Test.add_pull,q.read_reveal,add_assoc]; rfl

/-- Any quote gives a Chorus; for mic entropy use past-depth rebate. -/
lemma chorus (m) {b p} (k : (q.trip m).Quote b p) :
    ∃ F, q.Chorus p F := by
  obtain ⟨τ,_,_,_,u,read⟩ := k.fresh none
  obtain ⟨G,rfl,s,g,h⟩ := u rfl
  let F : t.Frame r := ⟨τ,tap (y t r).sym + G,g⟩
  have l : τ.Live F.deck (horn t r).sym :=
    .le (((horn t r).from_root _).trans Test.fst_le)
  refine ⟨F,l,?_,?_⟩
  · have j := rebate g s
    have e := g.H_mono l (h := (q.trip m).y.sym) (fun _ _ e => (horn t r).read.injective e)
    change _ ≤ τ.H _ _ + (q.pal m).s.H * (q.trip m).leak
    rw [← (horn t r).e]
    change (q.trip m).y.e ≤ τ.H (tap (q.trip m).y.sym + G) _ + _
    linarith only [j,e,h]
  · intro c len z d A f
    have e := (read (marks c) (q.allowed m _ b len) z d 0 (Test.exact 1 f)).2
    let T := ((((t.read r).ctx c).reveals 0) + Test.exact 1 f : Exact c.Ω).pull (q.line c z)
    change (t.lyr r p).ent c f =
      (τ.enlarge z.roots).p (widen (J := DeskTheory.plain) (tap (y t r).sym) + widen (J := DeskTheory.plain) G + T) -
      τ.p (widen (J := DeskTheory.plain) (tap (y t r).sym) + widen (J := DeskTheory.plain) G) at e
    have s' : F.deck.stamp 0 = F.deck := by simp [F,tap,s]
    have p0 : τ.p (tap (y t r).sym + G) = 0 := (congrArg τ.p s'.symm).trans F.good.zero
    rw [Test.widen_plain,Test.widen_plain,p0,sub_zero] at e
    exact e.trans (q.wings_price c z f l s' d).symm
