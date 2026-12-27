module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Portal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Sheet.Act
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Sheet.Clear
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Sheet.Curtain
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Deck

/-!
# Entering the inserted nodes

On meromorphic, Laurent, disc panels.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Opposite BSD.Common

namespace BSD.P3.Raw
open P4

/-- Panel asks for no depth conditions at the coefficient prime. -/
def Panel.Loose (P : Panel) (p : Nat.Primes) : Prop :=
  ∀ d, ¬ P.Wants (.finite (ratPlace p)) d

lemma Panel.Loose.mero {p : Nat.Primes} {S} (h : p ∈ S) : (mero S).Loose p :=
  fun _ hd => hd.1 (by simpa)

lemma Panel.Loose.jet {p q : Nat.Primes} (h : p ≠ q) (d) :
    (jet (.finite (ratPlace q)) d).Loose p := by
  rintro _ ⟨eqn, _⟩
  apply h
  simpa using eqn

lemma Panel.Loose.laur (v p) : (laur v).Loose p :=
  fun _ hd => hd

namespace Sheet
variable {C : Context} {N : Node} (D : Sheet C)

/-- Map induced by portal. -/
abbrev enter (a : Wheel C N) (A : Primary) (c p n) :
    (D.V a).obj (A.obj.floe p n) ⟶ N.panel.obj (D.deck a.val A c p n) :=
  N.panel.map _ (N.panel.ready (D.portal_fits a.valid A c p n))

lemma isIso_enter (a : Wheel C N) (A c p n) (h : N.panel.Loose p) :
    IsIso (D.enter a A c p n) := by
  have := D.isIso_portal a.valid A c p n
  have r : N.panel.Ready (inv (D.portal a.val A c p n)) := by
    intro v d w
    have he : v ≠ .finite (ratPlace p) := fun e => h d (e ▸ w)
    apply (D.portal_inv_fits a.valid A c p n v).allows
    simp [Primary.credit, he]
  refine ⟨N.panel.map _ r, ?_, ?_⟩
  · rw [enter,Panel.map_map, Panel.congr_map (IsIso.hom_inv_id _), Panel.map_id]
  · rw [enter,Panel.map_map, Panel.congr_map (IsIso.inv_hom_id _), Panel.map_id]

instance {v} (a : Wheel C (.laur v)) (A c p n) :
    IsIso (D.enter a A c p n) :=
  D.isIso_enter a A c p n (.laur v p)

@[reassoc] lemma enter_jump (a : Wheel C N) (A c p n) {N'} (h : N ≤ N') :
    D.enter a A c p n ≫ Node.jump _ h =
      (D.jump a.val h).app _ ≫ D.enter (a.up h) A c p n :=
  Node.map_jump h _

@[reassoc] lemma enter_rise (a : Wheel C N) {c d} (w : c ≤ d) (A p n)
    (r : N.panel.Ready (D.deckRes D a.val a.val A c d p n)) :
    D.enter a A c p n ≫ N.panel.map _ r = D.enter a A d p n := by
  rw [enter, Panel.map_map, Panel.congr_map (D.portal_rise a.valid w A p n)]

@[reassoc] lemma enter_melt (a : Wheel C N) (A c p)
    {n m : ℕ} (u : op n ⟶ op m)
    (r : N.panel.Ready (D.deckMelt a.val A c p u)) :
    D.enter a A c p n ≫ N.panel.map _ r =
      (D.V a).map (A.obj.thaw p u) ≫ D.enter a A c p m := by
  rw [enter, enter, view_map, Panel.map_map, Panel.map_map,
    Panel.congr_map (D.portal_melt a.valid A c p u)]

@[reassoc] lemma enter_map (a : Wheel C N) {A B : Primary}
    (f : A.obj ⟶ B.obj) (c p n)
    (r : N.panel.Ready (D.deckMap (A := A) (B := B) a.val f c p n)) :
    D.enter a A c p n ≫ N.panel.map _ r =
      (D.V a).map (f.floe p n) ≫ D.enter a B c p n := by
  rw [enter, enter, view_map, Panel.map_map, Panel.map_map,
    Panel.congr_map (D.portal_map a.valid (A := A) (B := B) f c p n)]

variable {D} {E : Sheet C} {a b : Wheel C N} {c d : ℝ}


@[reassoc]
lemma enter_res (f : D ≤ E) (h : a.val ≤ b.val)
    (e : a.val.root = b.val.root) (w : c ≤ d) (A p n)
    (r : N.panel.Ready (D.deckRes E a.val b.val A c d p n)) :
    D.enter a A c p n ≫ N.panel.map _ r =
      (move f le_rfl h).app _ ≫ E.enter b A d p n := by
  rw [move_app, enter, enter, Panel.map_map, Panel.map_map,
    Panel.congr_map (portal_res (Pass.ofWheel f h) e w A p n)]

open P2

private lemma switch_clear (f : D ≤ E) (h : a.val ≤ b.val)
    (w : a.val.CanSwitch b.val c d) (A p n)
    (r : N.panel.Ready (D.deckRes E a.val b.val A c d p n))
    {z : Paint → (A.obj.floe p n ⟶ A.obj.floe p n)}
    (lz : N.Label b.val.face z)
    (ez : ∀ x, Good b.val x →
      z x = (A.obj.ice p n).spin (x b.val.root * (x a.val.root)⁻¹))
    (g : GQ) (color : ∀ x, Good b.val x →
      let r := x b.val.root * (x a.val.root)⁻¹
      (A.obj.ice p n).spin r = (A.obj.ice p n).spin g ∧ gaussChar r = gaussChar g) :
    D.enter a A c p n ≫ N.panel.map _ r =
      (move f le_rfl h).app _ ≫ E.act b z ≫ E.enter b A d p n := by
  rw [act_ext E b lz (.const _) (fun x hx => (ez x hx).trans (color x hx).1),
    act_const, view_map, move_app, enter, enter, Panel.map_map, Panel.map_map, Panel.map_map,
    Panel.congr_map (portal_clear (Pass.ofWheel f h) w A p n g color)]

@[reassoc] private lemma move_move_app {N' N''} {F : Sheet C}
    {b : Wheel C N'} {s : Wheel C N''} (f : D ≤ E) (k : N ≤ N') (h : a.val ≤ b.val)
    (g : E ≤ F) (l : N' ≤ N'') (i : b.val ≤ s.val) (M) :
    (move f k h).app M ≫ (move g l i).app M =
      (move (f.trans g) (k.trans l) (h.trans i)).app M :=
  NatTrans.congr_app (move_move f k h g l i) M

private lemma switch_laur {v} {a b : Wheel C (.laur v)} (f : D ≤ E) (h : a.val ≤ b.val)
    (w : a.val.CanSwitch b.val c d) (A p n)
    (r : (Node.laur v).panel.Ready (D.deckRes E a.val b.val A c d p n))
    {z : Paint → (A.obj.floe p n ⟶ A.obj.floe p n)}
    (lz : (Node.laur v).Label b.val.face z)
    (ez : ∀ x, Good b.val x →
      z x = (A.obj.ice p n).spin (x b.val.root * (x a.val.root)⁻¹))
    :
    D.enter a A c p n ≫ (Node.laur v).panel.map _ r =
      (move f le_rfl h).app _ ≫ E.act b z ≫ E.enter b A d p n := by
  by_cases ne : a.val.root = b.val.root
  · exact switch_clear f h w A p n r lz ez 1 (by simp [ne])
  have leaf : b.val.Leaf a.val.root := ⟨h.1 a.val.root_mem,ne⟩
  have hz : IsLocallyConstant (fun g => ((A.obj.ice p n).spin g⁻¹, gaussChar g⁻¹)) :=
    ((FRep.lc_spin _).prodMk gaussChar_isLocallyConstant).comp_continuous continuous_inv
  refine deck_detect b.valid leaf hz ?_
  intro s hs i rt face wind g mono
  let r' : (Node.laur v).panel.Ready (E.deckRes E b.val s A d d p n) :=
    fun _ _ h => h.elim
  change (_ ≫ _) ≫ (Node.laur v).panel.map _ r' =
    (_ ≫ _) ≫ (Node.laur v).panel.map _ r'
  let u : Wheel C (.laur v) := ⟨s,hs.ok v⟩
  have w' : a.val.CanSwitch u.val c d := by
    refine ⟨fun e => (ne (e.trans rt)).elim, ?_⟩
    intro _ k t p
    have le := wind k t
    have q := w.move ne k t (p.trans_le le)
    exact ⟨(mul_le_mul_of_nonneg_left le (Real.exp_pos _).le).trans q.1,q.2⟩
  rw [Category.assoc, Panel.map_map,
    Panel.congr_map (deckRes_deckRes (Pass.ofWheel f h) ⟨le_rfl,i,b.valid,hs⟩ w
      (Stars.Aster.canSwitch_same rt.symm le_rfl) A p n),
    Category.assoc, Category.assoc,
    enter_res (b := u) le_rfl i rt.symm le_rfl A p n r',
    act_move_assoc _ _ _ lz, move_move_app_assoc]
  refine switch_clear f (h.trans i) w' A p n _ (lz.mono le_rfl i.1) ?_ g⁻¹ ?_
  · intro x hx
    rw [ez x (hx.of_le i), show u.val.root = b.val.root from rt]
  intro x hx
  have hy : u.val.Leaf a.val.root := ⟨i.1 leaf.1, fun e => ne (e.trans rt)⟩
  simpa only [mul_inv_rev, inv_inv, Prod.mk.injEq] using mono _ (hx _ hy)

/-- Change of root across the étale bridge.
The coefficient action is by relative colour, new root times inverse old root.
A representative equal to this on good paints suffices. -/
@[reassoc]
lemma enter_switch_of (f : D ≤ E) (h : a.val ≤ b.val)
    (w : a.val.CanSwitch b.val c d) (A p n)
    (r : N.panel.Ready (D.deckRes E a.val b.val A c d p n))
    {z : Paint → (A.obj.floe p n ⟶ A.obj.floe p n)}
    (lz : N.Label b.val.face z)
    (ez : ∀ x, Good b.val x →
      z x = (A.obj.ice p n).spin (x b.val.root * (x a.val.root)⁻¹)) :
    D.enter a A c p n ≫ N.panel.map _ r =
      (move f le_rfl h).app _ ≫ E.act b z ≫ E.enter b A d p n := by
  obtain ⟨v,hv⟩ : ∃ v, N ≤ Node.laur v := by
    cases N with
    | glob _ => exact ⟨.infinite ratInf,.toLaur ..⟩
    | disc q => exact ⟨_,.incl q⟩
    | laur v => exact ⟨v,le_rfl⟩
  rw [← cancel_mono (Node.jump _ hv), Category.assoc, Node.map_jump, enter_jump_assoc,
    switch_laur (a := a.up hv) (b := b.up hv) f h w A p n _ (lz.mono hv le_rfl) ez,
    Category.assoc, Category.assoc, enter_jump, ← move_up E b hv,
    act_move_assoc _ _ _ lz, ← move_up D a hv, move_move_app_assoc, move_move_app_assoc]

@[reassoc] lemma enter_switch (f : D ≤ E) (h : a.val ≤ b.val)
    (w : a.val.CanSwitch b.val c d) (A p n)
    (r : N.panel.Ready (D.deckRes E a.val b.val A c d p n))
    (t : N.Hue (A.obj.ice p n).spin) :
    D.enter a A c p n ≫ N.panel.map _ r =
      (move f le_rfl h).app _ ≫
        E.act b (fun x => (A.obj.ice p n).spin (x b.val.root * (x a.val.root)⁻¹)) ≫
        E.enter b A d p n :=
  enter_switch_of f h w A p n r
    (t.relative b.val.root_mem (h.1 a.val.root_mem)) (fun _ _ => rfl)

@[reassoc] lemma enter_switch_laur {v} {a b : Wheel C (.laur v)}
    (f : D ≤ E) (h : a.val ≤ b.val)
    (w : a.val.CanSwitch b.val c d) (A p n) :
    D.enter a A c p n ≫ ((D.deckRes E a.val b.val A c d p n).localMap v).mapL =
      (move f le_rfl h).app _ ≫
        E.act b (fun x => (A.obj.ice p n).spin (x b.val.root * (x a.val.root)⁻¹)) ≫
        E.enter b A d p n :=
  enter_switch f h w A p n (fun _ _ h => h.elim) (.laur (FRep.lc_spin _))

end Sheet
end BSD.P3.Raw

end OAI.NumberTheory.BirchSwinnertonDyer
