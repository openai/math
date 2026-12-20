module
public import OAI.NumberTheory.EllipticRank.Oscillator.Rig
public import OAI.NumberTheory.RankCircuits.NSA.Extrema

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.Butterfly.Rig
open NSA Growth HX HX.Obj HX.Swatch Dice
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : Sig G} {C : HX G kx} {X : C.Obj} {n : ℕˢ}

local notation "Row" => Swatch (Dice n) X

def bill (A : Row) (x) :=
  (flat _ (A.val x)).loss A + A.loss (flat _ (A.val x))

variable [Testable (Dice n)]

@[legal] theorem legal_bill : Legal (bill (n:=n) (X:=X)) := by unfold bill; legal

private theorem shuffle {f : Dice n → Dice n → G.R} (lf : Legal f) :
    ravg (fun x => ravg (f x)) =
      ravg (fun z => ravg (fun x => f x (turn z x))) := by
  let τ (p : Dice n ×ᵢ Dice n) := ipair (isnd p) (turn (ifst p) (isnd p))
  have e : Function.Bijective τ := by
    unfold τ Function.Bijective Function.Injective Function.Surjective
    standardize
    constructor
    · rintro ⟨a,b⟩ ⟨c,d⟩ h
      obtain ⟨rfl,g⟩ := Prod.mk.inj h
      congr 1
      funext i
      simpa using congrFun g i
    · rintro ⟨a,b⟩
      exact ⟨⟨fun i => b i ^^ a i,a⟩,by simp⟩
  have : Legal τ := by unfold τ; legal
  let pne : Nonempty (Dice n ×ᵢ Dice n) := ⟨ipair blank blank⟩
  have g := ravg_reindex τ this e (f:=fun p => f (ifst p) (isnd p)) (by legal)
  rw [ravg_prod (I:=Dice n) (J:=Dice n) (by legal),ravg_prod (f:=fun p : Dice n ×ᵢ Dice n => f (ifst p) (isnd p)) (by legal)] at g
  simpa [τ] using g.symm

theorem medoid (A : Row) (same : ∀ z, A.loss (A.roll (turn z)) = 0)
    {x} (best : ∀ y, bill A x ≤ bill A y) :
    A.Like (flat _ (A.val x)) := by
  have rev (z) : (A.roll (turn z)).loss A = 0 := by
    have v := volume_balance A (A.roll (turn z))
    rw [same,roll_vol _ (turn_inv z).bijective] at v
    exact (add_right_cancel v).symm
  have zero : ravg (bill A) = 0 := by
    unfold bill
    rw [ravg_add (I:=Dice n)] <;> try legal
    simp only [loss,flat_val]
    rw [shuffle (f:=fun x y => (A.val x).leak (A.val y)) (by legal),
        shuffle (f:=fun x y => (A.val y).leak (A.val x)) (by legal)]
    simp only [loss,roll_val] at same rev
    simp [same,rev]
  have b : bill A x ≤ 0 := by
    rw [← zero]
    exact (ravg_const (I:=Dice n) (bill A x)).symm.trans_le (lift_avg_le best)
  unfold bill at b
  constructor <;> linarith [A.loss_nonneg (flat _ (A.val x)),(flat _ (A.val x)).loss_nonneg A]

variable {r : Rig n X}

/-- Output up to `Like`, for a shaded input. -/
structure Impression (r : Rig n X) (A : Row) (U : X.Sub) : Prop where
  shade : r.Shaded A
  path : ∃ a, r.Walks a ∧ a 0 = A ∧ (r.fixup (a n)).Like (flat _ U)

/-- A sufficient condition for coherence. -/
structure Ink (r : Rig n X) (A : Row) : Prop where
  shade : r.Shaded A
  lit (x) : A.Soft (r.xorLane x)

theorem develop {I : NSA.Obj} [Testable I] {w : I → ℕˢ → Row}
    (l : Legal w) (m : ∀ i, r.Walks (w i)) (ink : ∀ i, r.Ink (w i 0)) :
    ∃ u : I → X.Sub, Legal u ∧ ∀ i, r.Impression (w i 0) (u i) := by
  obtain ⟨x,j,best⟩ := Legal.choose_min (J:=fun _ : I => Dice n)
    (f:=fun i => bill (r.fixup (w i n))) (by legal) (by legal)
  refine ⟨fun i => (r.fixup (w i n)).val (x i),by legal, fun i =>
    ⟨(ink i).shade,w i,m i,rfl,medoid _ (fun z =>
      (m i).coherent (ink i).shade z ((ink i).lit z)) (best i)⟩⟩

namespace Impression
variable {A B : Swatch (Dice n) X} {U V : X.Sub}

theorem dim (h : r.Impression A U) : U.dim = A.vol := by
  obtain ⟨a,w,rfl,l⟩ := h.path
  rw [← flat_vol (I:=Dice n),← l.vol,fixup_vol,w.volume]

theorem leak (h : r.Impression A U) (g : r.Impression B V) : U.leak V = A.loss B := by
  obtain ⟨a,p,rfl,l⟩ := h.path
  obtain ⟨b,q,rfl,m⟩ := g.path
  rw [← flat_loss (I:=Dice n),← l.loss m,fixup_loss,p.loss_eq q h.shade g.shade]

theorem unique (h : r.Impression A U) (g : r.Impression A V) : U = V := by
  rw [le_antisymm_iff, ← Sub.leak_eq_zero, ← Sub.leak_eq_zero, h.leak g,g.leak h]
  simp

omit [Testable (Dice n)] in
private theorem const_roll (f : X.End) (U : X.Sub) (x : Dice n) :
    ((flat _ U).act f).roll (turn x) = flat _ (f.image U) := rfl

private theorem like_roll {A : Row}
    (l : (r.fixup A).Like (flat _ U)) (x) :
    (r.fixup (A.roll (turn x))).Like (flat _ ((r.xorLane x).image U)) := by
  have s := (l.act (r.xorLane x).hom).roll (turn_inv x).bijective
  rw [const_roll,← fixup_roll] at s
  exact s

theorem turn_roll (h : r.Impression A U) (x) :
    r.Impression (A.roll (turn x)) ((r.xorLane x).image U) := by
  obtain ⟨a,p,rfl,l⟩ := h.path
  exact ⟨h.shade.roll x,_,p.roll x,rfl,like_roll l x⟩

theorem of_flat (split : ∀ j, (r.mask j).image U ≤ U)
    (lit : ∀ x, (r.xorLane x).image U = U) :
    r.Impression (flat _ U) U := by
  refine ⟨fun j => soft_of_all (fun _ => split j), fun _ => flat _ U,
    ⟨by legal,fun j _ => Swatch.ext fun _ => ((r.proj j).gate_self (split j)).symm⟩,rfl,?_⟩
  rw [show r.fixup (flat _ U) = flat _ U by exact Swatch.ext lit]

/-- Transfer supported action along a compatible route using `map_flap`. -/
theorem route (h : r.Impression A U) (g : r.Impression B V)
    (f : X.End) (m : ℕˢ → Lane (Dice n) X X)
    (l : Legal m)
    (comm : ∀ k x, ((m k).val x).comp (r.mask k) = (r.mask k).comp ((m k).val x))
    (lo : ∀ k x, ((m (k+1)).val x).comp (r.mask k) = ((m k).val x).comp (r.mask k))
    (hi : ∀ k x, ((m (k+1)).val x).comp (Hom.id X - r.mask k) =
        ((m k).val (switch k x)).comp (Hom.id X - r.mask k))
    (last : ∀ x, f.comp (r.xorLane x) = (r.xorLane x).hom.comp ((m n).val x))
    (first : ∀ x, ((m 0).val x).image (A.val x) ≤ B.val x) :
    f.image U ≤ V := by
  obtain ⟨a,p,rfl,w⟩ := h.path
  obtain ⟨b,q,rfl,v⟩ := g.path
  have e : (r.fixup (a n)).act f = r.fixup ((a n).map (m n)) := by
    refine Swatch.ext fun i => ?_
    simp only [act_val,fixup_val,map_val]
    rw [← Hom.image_comp,last,Hom.image_comp]
  rw [← Sub.leak_eq_zero, ← flat_loss (I:=Dice n),
    show flat (Dice n) (f.image U) = (flat _ U).act f by rfl,
    ← (w.act f).loss v,e,fixup_loss]
  have z : ((a 0).map (m 0)).loss (b 0) = 0 := by
    simp [loss,fun i => Sub.leak_eq_zero.mpr (first i)]
  apply le_antisymm (le_trans ?_ z.le) (loss_nonneg ..)
  have i : Legal a := p.nice
  have j : Legal b := q.nice
  refine Legal.descend (f:=fun k => ((a k).map (m k)).loss (b k))
    (by legal) r.short fun k s => ?_
  rw [p.step k s,q.step k s]
  exact map_flap _ _ (r.proj _) (turn_inv _).bijective _ _ (comm k) (lo k) (hi k)

end Impression
end OAI.NumberTheory.RankCircuits.Butterfly.Rig
