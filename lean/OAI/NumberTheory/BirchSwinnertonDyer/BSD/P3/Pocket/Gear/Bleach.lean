module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Pocket.Gear.Console.Relay

/-!
# Transfer loss paid through a monochrome check

Under finite-depth detection (`Fade`) at empty-middle forks, the
wallet lets us prove any transfer vanishing by demonstrating it
at direct crossings, even with a shared edge.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Pocket

open _root_.CategoryTheory CategoryTheory Limits Common Raw SharedCat FM P4 P2 Stars

namespace Gear

structure Receive (g : Gear) where
  U : Shape
  k : g.Sharp U
  i : ℝ
  hi : i ∈ U.leaves

variable {g : Gear} {fee : ℝ} {pool : Set Window}

namespace Receive
variable (R : g.Receive)

abbrev b := R.k.slot
abbrev x := R.U.w R.i
abbrev dye := Dye g.S R.x

lemma plain : R.dye (white R.x) := ⟨le_rfl,R.k.ok.1.2 R.i⟩

lemma leaf : R.b.val.Leaf R.i := Shape.star_leaf.mpr R.hi

abbrev star (w : Spoke) := R.b.val.setWind R.i w

variable {w l r : Spoke}

abbrev stained (d : R.dye w) : g.slot :=
  ⟨R.star w, Base.Short.setWind R.k.ok R.i d.hue
    ((R.k.ok.2 _ R.leaf).of_le d.le)⟩

lemma sub (d : R.dye w) : R.b.val ≤ (R.stained d).val := by
  exact (R.b.val.setWind_self R.i).symm.trans_le ( R.b.val.setWind_antitone R.i
    (show w ≤ R.b.val.wind R.i from d.le))

lemma mark (d : R.dye w) : (R.stained d).val.spoke R.i = w :=
  R.b.val.setWind_wind_self _ _

lemma clean : R.stained R.plain = R.b := Subtype.ext (R.b.val.setWind_self _)

lemma cover (c : g.Console) (d : R.dye w) : c.Cased (R.stained d) :=
  ⟨c.room,(c.caseOf R.k).face,Wheel.valid _⟩

lemma short : ShortWind g.L (white R.x) := by
  obtain ⟨a,b,h,k⟩ := R.k.short _ R.hi
  exact ⟨a,b,h,fun _ => k⟩

/-- Vanishing after transfer in actual. -/
def Faint (c : g.Console) (y : PEl (g.principal R.b)) (w : Spoke) (p : ℝ) : Prop :=
  ∀ d : R.dye w,
    pap (c.horn (R.cover c d) p)
      (Console.relink R.b (R.stained d) (R.sub d) y) = 0

lemma after (c : g.Console) {y : PEl (g.principal R.b)} {p : ℝ}
    (f : R.Faint c y (white R.x) p) :
    pap (c.horn (c.caseOf R.k) p) y = 0 := by
  have abstract (a : g.slot) (eq : a = R.b) (h : c.Cased a) (l : R.b.val ≤ a.val)
      (z : pap (c.horn h p) (Console.relink R.b a l y) = 0) :
      pap (c.horn (c.caseOf R.k) p) y = 0 := by
    subst a
    rwa [Console.relink_self] at z
  exact abstract _ R.clean (R.cover c R.plain) _ (f R.plain)

end Receive

namespace Console

variable (c : g.Console) {T U : Shape} {d e : ℝ}

def Fade (fee : ℝ) (pool : Set Window) : Prop :=
  ∀ (R : g.Receive) (y : PEl (g.principal R.b)) (w l r : Spoke) (p q : ℝ),
  (g.field fee pool).Ok R.U p →
  R.dye w → R.dye l → R.dye r → w = l + r → p ≤ q → Fork g.S w l r p q →
  R.Faint c y l q → R.Faint c y r q → R.Faint c y w p

/-- Connector crossing from a path budget. Vary the lag of the old
root while keeping other receiving lags fixed. -/
private lemma crossing (fund : g.Funds fee pool) (k : (g.field fee pool).Ok U e)
    (cost : (g.field fee pool).Guards T d U e)
    (m : T.root ∈ U.leaves) (live : ∃ t, U.Pos t) :
    Blends g.S g.M (U.w T.root) d e := by
  obtain ⟨t,p⟩ := live
  let R : g.Receive := ⟨U,k.sharp,T.root,m⟩
  have n := Shape.leaf_ne m
  refine fund.crossing _ (k.fits WithTop.coe_ne_top _ m) R.short
    ⟨_,p _ m⟩ _ _ (WithTop.coe_le_coe.mp k.fee) (fun z hz => ?_)
  let s := Function.update t T.root (z + t U.root)
  have pos : U.Pos s := by
    intro j mj
    obtain rfl|ne := eq_or_ne j T.root
    · simpa [Shape.lag,s,n.symm]
    · simpa [Shape.lag,s,n.symm,ne] using p j mj
  have l := cost.diff n s pos
  rw [show s U.root - s T.root = -z by simp [s,n.symm]] at l
  exact l

/-- To show vanishing across a finite path with budget, check every
direct crossing to the receiving star or restriction thereof. -/
lemma bleach (fund : g.Funds fee pool) (fade : c.Fade fee pool)
    (h : g.Sharp T) (k : (g.field fee pool).Ok U e)
    (p : T.Path U) (cost : (g.field fee pool).Guards T d U e)
    (x : c.A.E T.face)
    (check : ∀ (b : g.slot), k.sharp.slot.val ≤ b.val →
      ∀ q (v : c.RouteOK h.slot b d q),
        ap (Pro.const.map (c.cross v))
          (ap (c.hears h d).hom (c.A.read T d x)) = 0) :
    c.A.read U e (c.A.via p.sub x) = 0 := by
  by_cases live : ∃ t, U.Pos t
  swap
  · exact c.coarse k.sharp ((c.full fee pool).dead k.toLive (not_exists.mp live) _)
  obtain ⟨y,w⟩ := c.represent h x
  rw [c.silent (c.through w k.sharp p)]
  simp only [c.calibrate w] at check
  by_cases r : T.root = U.root
  · have v := c.route_same (c.caseOf h) (c.caseOf k.sharp) p.le r (cost.same r)
    exact c.silent_cross v (fun n => (n r).elim) y (check _ le_rfl _ v)
  have m := Shape.mem_leaves.mpr ⟨r,p.sub h.root⟩
  let R : g.Receive := ⟨U,k.sharp,T.root,m⟩
  apply R.after c
  refine crossing fund k cost m live (R.Faint c _) ?_
    (fun a l r u q A L R' split ge =>
      fade R _ a l r u q (k.grow (WithTop.coe_le_coe.mpr ge)) A L R' split)
  intro a q dye alone buys d'

  have n : (R.stained d').val.spoke h.slot.val.root = a := R.mark d'
  have v : c.RouteOK h.slot (R.stained d') d q :=
    ⟨c.caseOf h,R.cover c d',p.le.trans (R.sub d'),fun m =>
      ⟨fun e => (r e).elim,fun _ => n.symm ▸ buys m⟩⟩
  rw [relink_comp]
  exact c.silent_cross v (fun _ => n.symm ▸ alone) y (check _ (R.sub d') _ v)

end Console
end Gear
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Pocket
