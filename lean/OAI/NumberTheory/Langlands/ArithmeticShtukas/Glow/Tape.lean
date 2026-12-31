module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow.Day
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Row
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Rib.RibTape
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.CassetteSupport
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.RibRules

/-!
# Compare paid rows across a permutation

On account lots, a row read through the bourse is isomorphic
through any permutation of the batch preserving tags. If another
pair is compared through such a permutation, then any paid-row
arrows making a square with them as tapes also make a square
with them on rows.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow

open _root_.CategoryTheory LatticeModifications Cache PIT Peak Wall Supply Rees

variable {I : Type} {B : Machine I} {r : Roster} {S : Wall.Shape r}
    {x y : Pod S B} {H : Heart} {K : Type} {A : Mint H}
    {b : Bourse x y H K} {j : ℚ}

/-- The actual row for the article. -/
@[instance_reducible]
def check (b : Bourse x y H K) (j : ℚ) (a : Bracket x y) : Row K H.C :=
  ⟨b.base.obj a, (b.delta j).obj a, fun k => b.beta j k a⟩

abbrev Readout (b : Bourse x y H K) (j : ℚ) (a : Bracket x y)
    (X : Row K A.metal.C.Obj) :=
  X ≅ (check b j a).map A.up

variable {a d : Bracket x y} {X Y : Row K A.metal.C.Obj}
    {g : X ⟶ Y}

def Recorded (i : Readout b j a X) (t : Readout b j d Y)
    (g : X ⟶ Y) (f : Lots a d) : Prop :=
  b.pays _ _ f ∧ ∃ h : check b j a ⟶ check b j d,
    h.src = b.base.map f ∧ g ≫ t.hom = i.hom ≫ Row.mapHom h A.up

theorem Recorded.of [A.up.Faithful] (i : Readout b j a X) (t : Readout b j d Y)
    {f : Lots a d} (p : b.pays _ _ f)
    (s : g.src ≫ t.hom.src = i.hom.src ≫ A.up.map (b.base.map f))
    (z : g.tgt ≫ t.hom.tgt = i.hom.tgt ≫ A.up.map ((b.delta j).map f)) :
    Recorded i t g f := by
  let l := i.inv ≫ g ≫ t.hom
  have l₁ : l.src = A.up.map (b.base.map f) := by
    have inv : i.inv.src ≫ i.hom.src = 𝟙 _ := (Row.srcIso i).inv_hom_id
    rw [Row.comp_src, Row.comp_src, s, ← Category.assoc, inv, Category.id_comp]
  have l₂ : l.tgt = A.up.map ((b.delta j).map f) := by
    have inv : i.inv.tgt ≫ i.hom.tgt = 𝟙 _ := (Row.tgtIso i).inv_hom_id
    rw [Row.comp_tgt, Row.comp_tgt, z, ← Category.assoc, inv, Category.id_comp]
  refine ⟨p, ⟨b.base.map f,(b.delta j).map f, fun k => ?_⟩, rfl, Row.hom_ext _ _ s z⟩
  apply A.up.map_injective
  rw [Functor.map_comp, Functor.map_comp, ← l₁, ← l₂]
  exact l.comm k

namespace Account

variable {ok : Bracket x y → Prop} (k : Account b j ok)
include k

theorem ext {f g : check b j a ⟶ check b j d} (m : ok a) (e : f.src = g.src) :
    f = g := by
  refine Row.hom_ext _ _ e (k.joint m ?_)
  change ∀ z, (check b j a).cash z ≫ _ = (check b j a).cash z ≫ _
  intro z
  rw [f.comm, g.comm, e]

theorem swap (i : Readout b j a X) (t : Readout b j d Y)
    (m : ok a) (l : a.left = d.left) (r : a.right = d.right) (e : Rib a.box d.box) :
    ok d ∧ ∃ z : X ≅ Y, Recorded i t z.hom e.band := by
  have n := k.perm m l r e
  have p := k.pays e.band m n l r
  have q := k.pays e.rewind n m l.symm r.symm
  let u : check b j a ≅ check b j d := {
    hom := ⟨_,_,fun w => (k.natural e.band w m n l r).symm⟩
    inv := ⟨_,_,fun w => (k.natural e.rewind w n m l.symm r.symm).symm⟩
    hom_inv_id := by
      apply k.ext m
      refine (k.seq _ _ m n m p q).symm.trans ?_
      rw [Rib.band_rewind, k.id m]; rfl
    inv_hom_id := by
      apply k.ext n
      refine (k.seq _ _ n m n q p).symm.trans ?_
      rw [Rib.rewind_band, k.id n]; rfl }
  refine ⟨n, i ≪≫ Row.mapIso u A.up ≪≫ t.symm, p, u.hom, rfl, ?_⟩
  simp [Row.mapIso, Row.mapF]

theorem square {c e : Bracket x y} {U V : Row K A.metal.C.Obj}
    {i : Readout b j a X} {t : Readout b j d Y}
    {v : Readout b j c U} {w : Readout b j e V}
    {g₂ : Y ⟶ V} {g₃ : X ⟶ U} {g₄ : U ⟶ V}
    {r₁ r₂ r₃ r₄}
    (ma : ok a) (md : ok d) (mc : ok c) (me : ok e)
    (e₁ : Recorded i t g r₁) (e₂ : Recorded t w g₂ r₂)
    (e₃ : Recorded i v g₃ r₃) (e₄ : Recorded v w g₄ r₄)
    (comm : Tape.seq r₁ r₂ = Tape.seq r₃ r₄) :
    g ≫ g₂ = g₃ ≫ g₄ := by
  obtain ⟨p,h,s,z⟩ := e₁
  obtain ⟨p₂,h₂,s₂,z₂⟩ := e₂
  obtain ⟨p₃,h₃,s₃,z₃⟩ := e₃
  obtain ⟨p₄,h₄,s₄,z₄⟩ := e₄
  have sq : h ≫ h₂ = h₃ ≫ h₄ := by
    apply k.ext ma
    rw [Row.comp_src, Row.comp_src, s, s₂, s₃, s₄]
    refine (k.seq _ _ ma md me p p₂).symm.trans ?_
    rw [comm]
    exact k.seq _ _ ma mc me p₃ p₄
  rw [← cancel_mono w.hom, Category.assoc, Category.assoc, z₂, z₄,
    ← Category.assoc, ← Category.assoc g₃, z, z₃, Category.assoc, Category.assoc]
  refine congrArg (i.hom ≫ ·) ?_
  exact ((Row.mapF A.up).map_commSq ⟨sq⟩).w

end Account

/-! Explicit comparison for a spare channel on X crossing
between seed and tester. -/

variable (w : Batch B.N)

/-- Stamp / seed / spare / tester. -/
def spool (s j a : Batch B.N) :
    Rib ((w.mul (s.mul j)).mul a) ((w.mul s).mul (j.mul a)) :=
  ((Rib.assoc w s j).symm.wr a).trans (Rib.assoc _ _ _)

def pair {s s' a a' : Batch B.N} (σ : Tape B s s') (f : Tape B a a') :=
  ((σ.wl w).wr a).seq (f.wl (w.mul s'))

theorem spool_sq {s t a d : Batch B.N} (j) (σ : Tape B s t) (f : Tape B a d) :
    (spool w s j a).band.seq (pair w σ (f.wl j)) =
      (pair w (σ.wr j) f).seq (spool w t j d).band := by
  have h : (Rib.assoc w s j).symm.band.seq ((σ.wl w).wr j) =
      ((σ.wr j).wl w).seq (Rib.assoc w t j).symm.band := by
    rw [Rib.band_symm, Rib.band_symm]
    simpa using congrArg (fun p => ((Rib.assoc w s j).rewind.seq p).seq
      (Rib.assoc w t j).rewind) (Rib.band_assoc_mid w σ j).symm
  simp only [pair, spool, Rib.band_trans, Rib.band_wr, Tape.assoc]
  rw [← Tape.assoc (Rib.band _), Rib.band_assoc_left, Tape.assoc, Rib.band_assoc_right]
  rw [← Tape.assoc, ← Tape.wr_seq, h, Tape.wr_seq, Tape.assoc]
  rw [← Tape.assoc (Tape.wr (Rib.band _) a), (Rib.clear_band _).left, Tape.assoc]

variable (z : Batch B.N) (k : ∀ i, B.Mask i)

/-- Product with a static passive packet. -/
def stampTape {s t a d} (σ : MX B s t) (f : MX B a d) :=
  (((σ.wl w).wr a).seq (f.wl (w.mul t)) |>.wr z).tape k

lemma product_id {w : Kiosk B} {s t : w.Seed} (σ : w.hedge.Arrow s.grain t.grain)
    (a d : x.edict.Packet) (b : y.edict.Packet) (f) :
    Kiosk.product x y σ a d b b f (.id _ _) =
      stampTape w.left.batch (w.wy y b).box w.mask σ.shoot.mx f := by
  dsimp only [Kiosk.product]
  erw [MX.wl_id, MX.wl_id, MX.seq_id]
  rfl

theorem spool_stampTape {s t a d} (j) (σ : MX B s t) (f : MX B a d) :
    ((spool w s j a).wr z).band.seq (stampTape w z k σ (f.wl j)) =
    (stampTape w z k (σ.wr j) f).seq ((spool w t j d).wr z).band := by
  rw [Rib.band_wr, Rib.band_wr]
  change Tape.seq _ ((pair w (σ.tape k) ((f.tape k).wl j)).wr z) =
    Tape.seq ((pair w ((σ.tape k).wr j) (f.tape k)).wr z) _
  rw [← Tape.wr_seq, ← Tape.wr_seq, spool_sq]

theorem spool_free {j j' : Batch B.N} (s a) (τ : Tape B j j') :
    (spool w s j a).band.seq (pair w (Tape.id B s) (τ.wr a)) =
    (pair w (τ.wl s) (Tape.id B a)).seq (spool w s j' a).band := by
  have h : (Rib.assoc w s j).symm.band.seq (τ.wl (w.mul s)) =
      ((τ.wl s).wl w).seq (Rib.assoc w s j').symm.band := by
    rw [Rib.band_symm, Rib.band_symm]
    simpa using congrArg (fun p => ((Rib.assoc w s j).rewind.seq p).seq
      (Rib.assoc w s j').rewind) (Rib.band_assoc_right w s τ).symm
  simp only [pair, spool, Rib.band_trans, Rib.band_wr, Tape.wl_id,
    Tape.wr_id, Tape.id_seq, Tape.seq_id, Tape.assoc]
  rw [Rib.band_assoc_mid, ← Tape.assoc, ← Tape.wr_seq, h, Tape.wr_seq, Tape.assoc]

theorem spool_move {j j'} (s a) (τ : MX B j j') :
    ((spool w s j a).wr z).band.seq (stampTape w z k (MX.id B s) (τ.wr a)) =
    (stampTape w z k (τ.wl s) (MX.id B a)).seq ((spool w s j' a).wr z).band := by
  rw [Rib.band_wr, Rib.band_wr]
  change Tape.seq _ ((pair w (Tape.id B s) ((τ.tape k).wr a)).wr z) =
    Tape.seq ((pair w ((τ.tape k).wl s) (Tape.id B a)).wr z) _
  rw [← Tape.wr_seq, ← Tape.wr_seq, spool_free]

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow

