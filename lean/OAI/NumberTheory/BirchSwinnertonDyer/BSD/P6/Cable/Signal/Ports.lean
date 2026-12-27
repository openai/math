module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Cable.Signal.PortStub

/-!
# Static ports and the two-place pin

Entry point to the compressed Laurent-coordinate construction.
At depths d at or above the head, `Good.castUp` identifies the sections
at the high diagonal pole with the depth-d cut of the negative port.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Cable
open CategoryTheory P3.Vol _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Log P4 Wide SharedCat

variable {C : Type*} [Category* C] [Preadditive C] [CostCat C] [Linear ℝ C]
variable {I V : Type} {R : Type*} [Ring R] {W : C}

namespace Signal

variable [CostLinear ℝ C] [Nontrivial V]
variable [∀ A B : Raw R, TopologicalSpace (A ⟶ B)] [BSD.IsTopCat (Raw R)]
variable {s : Signal V R W} {b : PBase W I} {X Y Z : I → Oval V R}

namespace Good

/-- Negative port. -/
@[instance_reducible] def ports (hx : s.Good b X) : PCat b :=
  s.box.minus.ports hx

lemma thin_ports (hx : s.Good b X) (i : I) : (hx.ports.l i).Thin :=
  (s.box.minus.cert hx).thin i

/-- Negative-side prefix identification. -/
def castUp (hx : s.Good b X) {d : PLevel b.u} (hd : hx.head ≤ d) :
    hx.E (hx.upper hd) ⟶ hx.ports.cut d :=
  s.box.minus.castUp hx hd

instance (hx : s.Good b X) {d : PLevel b.u} (hd : hx.head ≤ d) : IsIso (hx.castUp hd) :=
  (s.box.minus_valid b).iso hx hd

@[reassoc]
lemma castUp_cutπ (hx : s.Good b X)
    {d e : PLevel b.u} (hd : hx.head ≤ d) (he : d ≤ e) :
    hx.castUp hd ≫ hx.ports.cutπ d e =
      hx.inc (hx.upper hd) (hx.upper (hd.trans he)) (fun i => s.D.high_mono (he i)) ≫
        hx.castUp (hd.trans he) :=
  (s.box.minus_valid b).shift hx hd he

/-- Positive port. -/
@[instance_reducible] def y (hx : s.Good b X) : PCat b :=
  s.box.plus.y hx

lemma thin_y (hx : s.Good b X) (i : I) : (hx.y.l i).Thin :=
  (s.box.plus.cert hx).thin i

variable (hx : s.Good b X) {d t : PLevel b.u} (g : s.Gates b X d t)

/-- The one-place prefix quotient at p. -/
def bandTo (g : s.Gates b X d t) : hx.band d t ⟶ hx.y.cut d :=
  s.box.plus.bandTo hx g

lemma splits : Splits (hx.readP g) (hx.bandTo g) :=
  (s.box.plus_valid b).splits hx g

instance : IsSplitEpi (hx.bandTo g) := by
  obtain ⟨k⟩ := hx.splits g
  exact ⟨⟨k.right⟩⟩

/-- The pin: two-place prefix quotient.
Sign convention: factor through the band at p (`false`). -/
def pin : hx.E g.top ⟶ hx.y.cut d :=
  hx.readTop g ≫ hx.bandTo g

lemma twine : Twine (hx.fromP g) (hx.fromQ g) (hx.pin g) :=
  .compose (hx.splitQ g) (by rw [fromP_read]; exact hx.splits g)

instance : IsSplitEpi (hx.pin g) := (hx.twine g).splitEpi

end Good

namespace Ready

/-- Static map on positive ports. -/
def mapY (hx : s.Ready b X) (hy : s.Ready b Y)
    {f : ∀ i, (X i).wide ⟶ (Y i).wide} {a : ℝ} (hf : s.ReadyMap b a f) :
    hx.y ⟶ hy.y :=
  s.box.plus.mapY hx hy hf

variable (hx : s.Ready b X) (hy : s.Ready b Y) (hz : s.Ready b Z)
variable {f g : ∀ i, (X i).wide ⟶ (Y i).wide} {a c : ℝ}
variable (hf : s.ReadyMap b a f)

lemma mapY_static : (hx.mapY hy hf).Static := rfl

lemma mapY_decay : (hx.mapY hy hf).mat.Decay b 0 (PMatrix.drop a) :=
  (s.box.plus.canSend hx hy hf).decay

lemma mapY_del (ha : a ≤ 0) : Del a (hx.mapY hy hf) :=
  (hx.mapY_decay hy hf).weaken ha (fun _ => le_rfl)

lemma mapY_congr (hg : s.ReadyMap b c g) (h : ∀ i, f i = g i) :
    hx.mapY hy hf = hx.mapY hy hg := by
  obtain rfl := funext h
  rfl

@[simp] lemma mapY_id : hx.mapY hx hx.idReady = 𝟙 hx.y :=
  (s.box.plus_valid b).id hx

lemma mapY_comp {k : ∀ i, (Y i).wide ⟶ (Z i).wide}
    (hk : s.ReadyMap b c k) :
    hx.mapY hy hf ≫ hy.mapY hz hk =
      hx.mapY hz (hf.comp hk hx.toGood hz.toGood) :=
  (s.box.plus_valid b).comp hx hy hz hf hk (hf.comp hk hx.toGood hz.toGood)

@[reassoc]
lemma mapY_comp_eq {k : ∀ i, (Y i).wide ⟶ (Z i).wide}
    {m : ∀ i, (X i).wide ⟶ (Z i).wide} {d : ℝ}
    (hk : s.ReadyMap b c k) (hm : s.ReadyMap b d m)
    (h : ∀ i, f i ≫ k i = m i) :
    hx.mapY hy hf ≫ hy.mapY hz hk = hx.mapY hz hm :=
  (hx.mapY_comp hy hz hf hk).trans (hx.mapY_congr hz _ _ h)

lemma mapY_add (hg : s.ReadyMap b a g) :
    hx.mapY hy (hf.add hg hx.toGood hy.toGood) = hx.mapY hy hf + hx.mapY hy hg :=
  (s.box.plus_valid b).add hx hy hf hg (hf.add hg hx.toGood hy.toGood)

lemma mapY_add_eq {m : ∀ i, (X i).wide ⟶ (Y i).wide} {d : ℝ}
    (hg : s.ReadyMap b c g) (hm : s.ReadyMap b d m) (h : ∀ i, f i + g i = m i) :
    hx.mapY hy hf + hx.mapY hy hg = hx.mapY hy hm := by
  obtain rfl := (funext h : (fun i => f i + g i) = m)
  exact ((s.box.plus_valid b).add hx hy hf hg hm).symm

@[simp] lemma mapY_zero : hx.mapY hy ReadyMap.zero = 0 := by
  have := hx.mapY_add_eq hy .zero .zero .zero (fun _ => zero_add _)
  exact add_left_cancel (this.trans (add_zero _).symm)

lemma mapY_neg : hx.mapY hy hf.neg = -hx.mapY hy hf :=
  eq_neg_of_add_eq_zero_left ((hx.mapY_add_eq hy hf.neg hf .zero
    (fun _ => neg_add_cancel _)).trans (hx.mapY_zero hy))

lemma mapY_vanishes
    (i : I) (d e : ℕ) (hd : (X i).head ≤ d) (he : (Y i).head ≤ e)
    (ha : (f i).Allows (s.D.low d) (s.D.low e))
    (r c) (hr : (hy.y.l i).d r ≤ e) (hc : d < (hx.y.l i).d c) :
    (hx.mapY hy hf).floor i r c = 0 :=
  (s.box.plus_valid b).vanishes hx hy hf i d e hd he ha r c hr hc

lemma mapY_respects {d e : PLevel b.u} (hd : hx.head ≤ d) (he : hy.head ≤ e)
    (ha : ∀ i, (f i).Allows (s.D.low (d i)) (s.D.low (e i))) :
    (hx.mapY hy hf).floor.Respects d e :=
  fun i => hx.mapY_vanishes hy hf i _ _ (hd i) (he i) (ha i)

/-- Strict maps are triangular through the heads. -/
lemma mapY_forward (h : ∀ i, (f i).Fits 1) : Forward (hx.mapY hy hf) := by
  apply (hx.mapY_static hy hf).forward_of_band (hx.bill.add hy.bill).div_rate
  · intro i; positivity
  intro i r c hr hc
  have ht : (X i).head + (Y i).head < (hx.y.l i).d c := by exact_mod_cast hc
  exact hx.mapY_vanishes hy hf i ((hx.y.l i).d c - 1) _
    (by omega) (by omega) ((h i).refl _) r c (by omega) (by omega)

@[reassoc]
lemma bandTo_cut
    {d t e u : PLevel b.u} (G : s.Gates b X d t) (G' : s.Gates b Y e u)
    (hl : ∀ i, ((f i).localMap s.D.p).Allows (-(t i:ℝ)) (-(u i:ℝ)))
    (hr : ∀ i, ((f i).localMap s.D.p).Allows (d i) (e i))
    (ha : ∀ i, (f i).Allows (s.D.low (d i)) (s.D.low (e i))) :
    hx.bandTo G ≫ (hx.mapY hy hf).cut d e =
      hx.onB hy.toGood hf.toGoodMap s.D.p (range d t) (range e u) hl hr ≫ hy.bandTo G' :=
  (s.box.plus_valid b).natural hx hy hf G G' hl hr ha

/-- Naturality of the pin for a four-endpoint move.
Only the empty and full mask allowances need to be passed. -/
@[reassoc]
lemma pin_cut
    {d t e u : PLevel b.u} (G : s.Gates b X d t) (G' : s.Gates b Y e u)
    (ha : ∀ i, (f i).Allows (s.D.low (d i)) (s.D.low (e i)))
    (hb : ∀ i, (f i).Allows (G.top i) (G'.top i)) :
    hx.pin G ≫ (hx.mapY hy hf).cut d e =
      hx.onE hy.toGood hf.toGoodMap G.top G'.top hb ≫ hy.pin G' := by
  have hl (i) : ((f i).localMap s.D.p).Allows ((range d t).l i) ((range e u).l i) := by
    rw [G.top_val i, G'.top_val i]
    exact hb i _
  have hr (i) : ((f i).localMap s.D.p).Allows (d i) (e i) := by
    simpa only [Station.low, s.D.diag_mem _ s.D.p_mem, neg_neg] using ha i s.D.p
  rw [Good.pin, Category.assoc, hx.bandTo_cut hy hf G G' hl hr ha]
  exact hx.read_onB_assoc hy.toGood hf.toGoodMap G.top G'.top hb s.D.p
    (range d t) (range e u) hl hr (fun i => (G.top_val i).le)
    (fun i => (G'.top_val i).le) _

@[reassoc]
lemma pin_shift {d t e u : PLevel b.u} (G : s.Gates b X d t) (G' : s.Gates b X e u)
    (he : e ≤ d) (ht : t ≤ u) :
    hx.pin G ≫ hx.y.cutπ d e =
      hx.inc G.top G'.top (fun i => s.D.pole_mono (he i) (ht i) (Finset.Subset.refl Finset.univ)) ≫
        hx.pin G' := by
  have h (i) : G.top i ≤ G'.top i :=
    s.D.pole_mono (he i) (ht i) (Finset.Subset.refl Finset.univ)
  have H := hx.pin_cut hx hx.idReady G G'
    (fun i => .id _ (s.D.low_anti (he i))) (fun i => .id _ (h i))
  rw [mapY_id, PCat.cut_id, hx.onE_id G.top G'.top h] at H
  exact H

end Ready

section Reindex

-- Sample reindexing identities; the data are actually defeq at
-- default transparency.
variable {J : Type} {r : J → I} {c : PBase W J}

lemma Good.reindex_y (hx : s.Good b X) (hr : b.CanReindex c r) :
    (PCat.reindex hr).obj hx.y = (hx.reindex hr).y := rfl

lemma Ready.reindex_mapY (hx : s.Ready b X) (hy : s.Ready b Y)
    {f : ∀ i, (X i).wide ⟶ (Y i).wide} {a} (hf : s.ReadyMap b a f)
    (hr : b.CanReindex c r) :
    (PCat.reindex hr).map (hx.mapY hy hf) =
      (hx.reindex hr).mapY (hy.reindex hr) (hf.reindex hr) := rfl

lemma Good.reindex_bandTo (hx : s.Good b X)
    {d t : PLevel b.u} (g : s.Gates b X d t) (hr : b.CanReindex c r) :
    hr.arch.functor.map (hx.bandTo g) = (hx.reindex hr).bandTo (g.reindex hr) := rfl

lemma Good.reindex_pin (hx : s.Good b X)
    {d t : PLevel b.u} (g : s.Gates b X d t) (hr : b.CanReindex c r) :
    hr.arch.functor.map (hx.pin g) = (hx.reindex hr).pin (g.reindex hr) := rfl

lemma Good.reindex_ports (hx : s.Good b X) (hr : b.CanReindex c r) :
    (PCat.reindex hr).obj hx.ports = (hx.reindex hr).ports := rfl

lemma Good.reindex_castUp (hx : s.Good b X)
    {d : PLevel b.u} (hd : hx.head ≤ d) (hr : b.CanReindex c r) :
    hr.arch.functor.map (hx.castUp hd) =
      (hx.reindex hr).castUp (d := d.reindex hr) (fun j => hd (r j)) := rfl

end Reindex

end Signal
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Cable
