module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Urn.Lamp.Mixed
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Lens

/-!
# Marker detector test for growth and blending

To verify growth or blending of pure urns, suffice lifts of
marker comparisons on a single active axis.

By the high criteria (`Mixed`), suffice lifts of high wire comparisons.
We read each side into the marker and apply the hatch criterion (`Lens`).
Indeed the fan on the active source transforms to a compatible fan on
the target; we get the hatches by the sturdiness lemma on each side,
transporting the source hatch by growth or tensor with a spectator.
Compatibility follows from the port comparison on sensors:

* a square with peek, i.e. reading into the marker, by descent
  from wire to panel;
* a square with increases from narrow pieces of the fan, by naturality.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Urn.Lamp
open P2 Log SharedCat _root_.CategoryTheory CategoryTheory Short _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Filter Lantern

variable {R : Realization} [R.World] {α β I J K : Type} [Finite I] [LinearOrder I]
    [Finite J] [LinearOrder J] [Finite K] [LinearOrder K]
    {b : Budget α} {A : α → AxBlock ℝ I} {w : α → Wrd I}
    {m : Letter → ℝ}

/-- Peeking into a panel is just projection. -/
private lemma peek_eq (R : Realization) [R.World] (A : α → AxBlock ℝ I) (w : α → Wrd I)
    (D : OTb b I) (P : Panel b I) :
    peek R A w D P = fun s =>
      (Γmap (QSlot.π (s.sense.X (w s.i)) (P.on s))).app (plate s D) :=
  funext fun _ => QSlot.Step.arrow_peek _

section grow
variable {c : Budget α} {B : α → AxBlock ℝ J}
variable {le : b.LinLe c} {e : I ↪ J} {h : ∀ i, (A i).Sub e (B i)}
    {u : Urn R b A w} {t : Urn R c B (fun i => (w i).reaxis e)}

variable (R A B le e h w)

private lemma grow_peek (P : Panel b I) (Q : Panel c J) (D : OTb b I) (d) :
    ((growPort R id le e h w).land D _ rfl).hom ≫
        peek R B (fun i => (w i).reaxis e) (growTw R id le e D) Q =
      (Seen.grow id (fun i => (h i).subset)).map (peek R A w D P) ≫
        (((growPort R id le e h w).panel P Q d).land D _ rfl).hom := by
  rw [peek_eq, peek_eq]
  let p := growPort R id le e h w
  exact funext fun s => without_expected_type
    (((p.test s).natRel_π (d s)).land (p.degree s D)).symm

private lemma grow_into (r : β → α)
    (D : OTb b I) (N : OTb (b.comp r) I) (hx : N ≤ higherTw r D)
    (hy : growTw R id (le.comp r) e N ≤ higherTw r (growTw R id le e D)) :
    ∃ g, tileG (fun i => (h i).subset) c r (into R A w .nil r hx) ≫
      (Seen.reindex r).map ((growPort R id le e h w).land D _ rfl).hom =
      Iso.hom g ≫ into R B (fun i => (w i).reaxis e) .nil r hy := by
  let p := growPort (a := b.comp r) (A := A ∘ r) (B := B ∘ r)
    R id (le.comp r) e (fun i => h (r i)) (w ∘ r)
  refine ⟨p.land N _ rfl, ?_⟩
  exact p.naturality_land rfl (pull_growTw (r := id) (le := le) r .rfl (le.comp r) D) hx hy

variable {R A B le e h w} (hu : u.Pure m) (ht : t.Pure m)

include hu ht

public lemma grows_beacon (x : I) {a} (ha : Lin b.u a)
    (hw : Slate a (hu.ctrl.tab m x))
    (g : ∀ s : Cut (Ctrl b.u ℝ), Slate a s.val →
      u.GrowsAt id le e h t (Panel.safe_beacon x s)
        (Panel.safe_beacon (e x) (s.onIndex id le.lin))) :
    u.Grows id le e h t := by
  let s := torch ha (hu.ctrl.tab m x)
  let s' := s.onIndex id le.lin
  have inc : ∀ i, (A i).s ⊆ (B i).s := fun i => (h i).subset
  let p := growPort R id le e h w
  have d := p.descends_panel _ _
    (u.reg (Panel.safe_beacon x s)) (t.reg (Panel.safe_beacon (e x) s'))
    (arranges_beacon R id le e x s)
  apply grows_high hu ht
  filter_upwards [torch_high ha x (hu.ctrl.tab m)] with D geo _
  obtain ⟨f,X,N,F,wide,size⟩ := geo
  let f' := f.reindex (c := c) id le.lin
  let gTw := growTw (a := b) R id le e
  have F' : f'.Fan (e x) (gTw X) (growTw R id (le.comp f.drop) e N) (gTw D) :=
    (F.relax (c := c) le.lin).inflate e (Ctrl.const c.u R.ref)
  have width : (gTw X).width (e x) = Ctrl.reindex id le.lin (X.width x) :=
    (Twist.width_inflate (Ctrl.const c.u R.ref) e (X.reindex id le.lin) x).trans
      (X.width_reindex id le.lin x)
  have tab : ht.ctrl.tab m (e x) = Ctrl.reindex id le.lin (hu.ctrl.tab m x) :=
    (hu.ctrl.mono le.lin).tab_reaxis m e x
  have size' : (le.lin.trans ha).mult 1 + ht.ctrl.tab m (e x) + ((gTw X).width (e x) + f'.depth)
      ≤ s'.val := by
    rw [tab,width]
    exact fun i => size i
  have hxt := ht.sturdy.wire F' (le.lin.trans ha) (wide_grow le e hu ht wide) size'
  have hxu := hatch_grow le.le inc (hu.sturdy.wire F ha wide size)
  exact hxu.lIso f'.fits hxt (g s (slate_torch ha _ hw) d D _ rfl)
    (grow_peek R A w B le e h _ _ D d)
    (grow_into R A w B le e h f.drop D N F.ND F'.ND)

end grow

section blend

variable (R A w)

private lemma peek_nil (D : OTb b I) : peek R A w D .nil = 𝟙 _ := Step.arrow_id _ _

private lemma into_id (r : β → α) (D : OTb b I) :
    into R A w .nil r (x := D) le_rfl =
      𝟙 ((Seen.reindex r).obj (seat R A w D .nil)) := by
  rw [into_eq]
  exact (rise_eq ..).trans (Step.arrow_id ..)

variable {B : α → AxBlock ℝ J} {C : α → AxBlock ℝ K} {v : α → Wrd J}
variable {e : I ↪ K} {f : J ↪ K}
    {h : ∀ i, (A i).Sub e (C i)} {k : ∀ i, (B i).Sub f (C i)}
    {hd : ∀ i, Disjoint (A i).s (B i).s}
    {u : Urn R b A w} {t : Urn R b B v}
    {z : Urn R b C (fun i => (w i).reaxis e * (v i).reaxis f)}

variable (B C v e f h k hd)

omit [Finite I] [LinearOrder I] [Finite J] [LinearOrder J] [Finite K] [LinearOrder K] in
private lemma fork_of (h : ∀ i, (A i).Sub e (C i)) (k : ∀ i, (B i).Sub f (C i))
    (hd : ∀ i, Disjoint (A i).s (B i).s) (i : α) :
    Forked (A i).s (B i).s (C i).s := ⟨(h i).subset,(k i).subset,hd i⟩

local notation "φ" => fork_of A B C e f h k hd
local notation "L" => stackPort R b e f h k hd w v

private lemma stack_peek (P : Panel b I) (Q : Panel b J) (U : Panel b K)
    (D : OTb b I) (E : OTb b J) (d) :
    ((L).land D E _ rfl).hom ≫
        peek R C (fun i => (w i).reaxis e * (v i).reaxis f) (joinTw R b e f D E) U =
      (Seen.tensor φ).map (peek R A w D P) (peek R B v E Q) ≫
        (((L).panel P Q U d).land D E _ rfl).hom := by
  rw [peek_eq, peek_eq, peek_eq]
  exact funext fun s => without_expected_type
    ((((L).test s).natRel_π (d s)).land ((L).degree s D E)).symm

private lemma stack_into (r : β → α)
    (D : OTb b I) (E : OTb b J) (N : OTb (b.comp r) I) (M : OTb (b.comp r) J)
    (hx : N ≤ higherTw r D) (hy : M ≤ higherTw r E)
    (hz : joinTw R (b.comp r) e f N M ≤ higherTw r (joinTw R b e f D E)) :
    ∃ g, (beamTopTensor φ r).map (into R A w .nil r hx) (into R B v .nil r hy) ≫
      (Seen.reindex r).map ((L).land D E _ rfl).hom =
      Iso.hom g ≫ into R C (fun i => (w i).reaxis e * (v i).reaxis f) .nil r hz := by
  let p := stackPort (A := A ∘ r) (C := B ∘ r) (D := C ∘ r)
    R (b.comp r) e f (fun i => h (r i)) (fun i => k (r i)) (fun i => hd (r i)) (w ∘ r) (v ∘ r)
  refine ⟨p.land N M _ rfl, ?_⟩
  exact p.naturality_land rfl (pull_joinTw r e f D E) hx hy hz

section

omit [R.World] [Finite I] [LinearOrder I] [Finite J] [LinearOrder J] [Finite K] [LinearOrder K]

private lemma join_comm (D : OTb b I) (E : OTb b J) :
    joinTw R b e f D E = joinTw R b f e E D :=
  Twist.boxplus_comm (Ctrl.const _ R.ref) (D.inflate _ e) (E.inflate _ f)

private lemma join_width (dj : Disjoint (Set.range e) (Set.range f))
    (D : OTb b I) (E : OTb b J) (x : I) :
    (joinTw R b e f D E).width (e x) = D.width x :=
  Twist.width_boxplus_inflate (r := Ctrl.const _ R.ref) (E := E) e f dj x

private lemma join_fan (r : Fringe b) {x : I} {X N D}
    (F : r.Fan x X N D) (E : OTb b J) :
    r.Fan (e x) (joinTw R b e f X E)
      (joinTw R r.top e f N (r.up E)) (joinTw R b e f D E) := by
  let p := Ctrl.const b.u R.ref
  have h1 := (F.inflate e p).boxplus (E.inflate p f) p
  have h2 : r.up (E.inflate p f) = (r.up E).inflate (Ctrl.const _ R.ref) f :=
    E.reindex_inflate r.drop r.lin p f
  rw [h2] at h1
  exact h1

end

variable {R A w B C v e f h k hd} (hu : u.Pure m) (ht : t.Pure m) (hz : z.Pure m)
include hu ht hz

public lemma blends_beacon_left (x : I) {a} (ha : Lin b.u a)
    (hw : Slate a (hu.ctrl.tab m x))
    (g : ∀ s : Cut (Ctrl b.u ℝ), Slate a s.val →
      u.BlendsAt t e f h k hd z (Panel.safe_beacon x s) Panel.safe_nil
        (Panel.safe_beacon (e x) s)) :
    u.Blends t e f h k hd z := by
  let s := torch ha (hu.ctrl.tab m x)
  have d := (L).descends_panel _ _ _
    (u.reg (Panel.safe_beacon x s)) (t.reg Panel.safe_nil)
    (z.reg (Panel.safe_beacon (e x) s))
    (arranges_beacon_left R b e f x s)
  refine blends_high hu ht hz (torch_high ha x (hu.ctrl.tab m)) (wide_high ht)
    fun dj D E geo _ _ hy => ?_
  obtain ⟨r,X,N,F,wide,size⟩ := geo
  have F' := join_fan R e f r F E
  have tab : hz.ctrl.tab m (e x) = hu.ctrl.tab m x :=
    congrFun (hu.ctrl.tab_stack m ht.ctrl e f dj).1 x
  have hr := hz.sturdy.wire F' ha (wide_join e f hu ht hz dj wide hy) (s := s)
    (by rw [tab, join_width R e f dj]; exact size)
  have hl := hatch_right φ (t.scan.repr (conc hy)) (hu.sturdy.wire F ha wide size)
  have peek := stack_peek R A w B C v e f h k hd _ _ _ D E d
  rw [peek_nil] at peek
  have sq := stack_into R A w B C v e f h k hd r.drop D E N _ F.ND le_rfl F'.ND
  rw [into_id] at sq
  exact hl.lIso r.fits hr (g s (slate_torch ha _ hw) d D E _ rfl) peek sq

public lemma blends_beacon_right (x : J) {a} (ha : Lin b.u a)
    (hv : Slate a (ht.ctrl.tab m x))
    (g : ∀ s : Cut (Ctrl b.u ℝ), Slate a s.val →
      u.BlendsAt t e f h k hd z Panel.safe_nil (Panel.safe_beacon x s)
        (Panel.safe_beacon (f x) s)) :
    u.Blends t e f h k hd z := by
  let s := torch ha (ht.ctrl.tab m x)
  have d := (L).descends_panel _ _ _
    (u.reg Panel.safe_nil) (t.reg (Panel.safe_beacon x s))
    (z.reg (Panel.safe_beacon (f x) s))
    (arranges_beacon_right R b e f x s)
  refine blends_high hu ht hz (wide_high hu) (torch_high ha x (ht.ctrl.tab m))
    fun dj D E _ geo hx _ => ?_
  obtain ⟨r,X,N,F,wide,size⟩ := geo
  have F' := join_fan R f e r F D
  simp only [join_comm R f e] at F'
  have tab : hz.ctrl.tab m (f x) = ht.ctrl.tab m x :=
    congrFun (hu.ctrl.tab_stack m ht.ctrl e f dj).2.1 x
  have hr := hz.sturdy.wire F' ha (wide_join e f hu ht hz dj hx wide) (s := s)
    (by rw [tab, join_comm R e f, join_width R f e dj.symm]; exact size)
  have hl := hatch_left φ (u.scan.repr (conc hx)) (ht.sturdy.wire F ha wide size)
  have peek := stack_peek R A w B C v e f h k hd _ _ _ D E d
  rw [peek_nil] at peek
  have sq := stack_into R A w B C v e f h k hd r.drop D E _ N le_rfl F.ND F'.ND
  rw [into_id] at sq
  exact hl.lIso r.fits hr (g s (slate_torch ha _ hv) d D E _ rfl) peek sq

end blend
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Urn.Lamp
