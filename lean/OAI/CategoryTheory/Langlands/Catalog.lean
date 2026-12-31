module

public import OAI.NumberTheory.Langlands.NSASpool
public import OAI.NumberTheory.Langlands.UFrame.StorageUltra
public import OAI.NumberTheory.Langlands.Stored.Induces
public import OAI.NumberTheory.Langlands.Wires.Running.Active
public import OAI.NumberTheory.Langlands.Wires.Size
import OAI.NumberTheory.Langlands.Wires.Sim
import OAI.NumberTheory.Langlands.ActiveShoes
import OAI.NumberTheory.Langlands.Wires.Sprint

/-!
# Activity for stepped through matrices

Construction of running structure in the following situation. We have
step-indexed arrows between wires (`Catalog`s). Their sequences are
interpreted in through matrices; image lengths converge and so do
wire ranks. Each through matrix is a fraction of such sequences.
-/

noncomputable section
namespace OAI.CategoryTheory.Langlands

open NumberTheory.Langlands
open scoped Ac Topology
open Filter

@[expose] public section
structure Catalog where
  N : Ac.{0}
  [tensor : Tensor N]
  σ : SpoolData N
  S : Store.{0}
  D : Ac.{0}
  ob : AF N D
  active : Active ob
  stored : Stored S active
  handles (t : S.Region) (ht : S.Tiny t) :
    ∃ X, σ.mass X = 1 ∧ ∃ f : Mor (ob X) (ob X), stored.IsHandle t f
  cost (d : ℝ) {X Y} : Mor (ob X) (ob Y) → ℝ
  cost_move (d m) {X Y} (f : Mor (ob X) (ob Y)) :
    cost d (stored.move m f) = cost d f
  cost_wr (d) {X Y} (f : Mor (ob X) (ob Y)) (Z) :
    cost d (active.wr f Z) = cost d f * σ.mass Z

attribute [instance] Catalog.tensor

abbrev Catalog.Mat (k : Catalog) (X Y : k.N) := Mor (k.ob X) (k.ob Y)
end

namespace Catalog
variable {I : Type} (U : UFrame I) (P : I → Catalog)
variable {C : Ac.{0}} [Abel C] [Depths C] [Measured C]

local notation "N'" => U.spool (fun i => Catalog.σ (P i))
local notation "atI" => U.spoolEval (fun i => Catalog.σ (P i))
local notation "SS" => U.store (fun i => Catalog.S (P i))

public abbrev Raw (X Y : N') :=
  ∀ i, Mor ((P i).ob (atI i X)) ((P i).ob (atI i Y))

local notation "Raw'" => Raw U P

public structure Chart (W : Wires N' C) where
  play (X Y : N') (f : Raw' X Y) : W.Mat X Y
  congr_ae (X Y) (f g : Raw' X Y) (e : ∀ᶠ i in U.f, f i = g i) :
    play X Y f = play X Y g
  play_wire {X Y} (f : Mor X Y) :
    play X Y (fun i => (P i).ob.map ((atI i).map f)) = W.wire.map f
  play_seq (X Y Z) (f : Raw' X Y) (g : Raw' Y Z) :
    play X Z (fun i => f i ≫ₐ g i) = play X Y f ≫ₐ play Y Z g
  play_add (X Y) (f g : Raw' X Y) :
    play X Y (fun i => f i + g i) = play X Y f + play X Y g
  cost (X Y) (f : Raw' X Y) (d) :
    Tendsto (fun i => (P i).cost d (f i)) U.f (𝓝 (W.crk d (play X Y f)))
  weight (X) : Tendsto (fun i => (P i).σ.mass (atI i X)) U.f (𝓝 (W.rank X))
  fraction (X Y) (f : W.Mat X Y) :
    ∃ a b, (play X X a).IsIso ∧ play X X a ≫ₐ f = play X Y b

namespace Chart

variable {U P} {W : Wires (U.spool fun i => (P i).σ) C} (c : Chart U P W)

public structure Plays (R : W.Running SS) : Prop where
  wh (X Y) (f : Raw' X Y) (Z) :
    R.active.wr (c.play X Y f) Z =
      c.play _ _ (fun i => (P i).active.wr (f i) (atI i Z))
  move (m : ∀ i, (P i).S.Move) (X Y) (f : Raw' X Y) :
    R.stored.move (U.cls m) (c.play X Y f) =
      c.play _ _ (fun i => (P i).stored.move (m i) (f i))
  handles : R.HasHandles
  handle (X) (t : ∀ i, (P i).S.Region) (s : Raw' X X)
      (h : ∀ᶠ i in U.f, (P i).stored.IsHandle (t i) (s i)) :
    R.stored.IsHandle (U.cls t) (c.play X X s)
  induces (X) (m : ∀ i, (P i).S.Move) (s : Raw' X X)
      (h : ∀ᶠ i in U.f, (P i).stored.Induces (m i) (s i)) :
    R.stored.Induces (U.cls m) (c.play X X s)

lemma congr (X Y) (f g : Raw' X Y) (h : ∀ i, f i = g i) :
    c.play X Y f = c.play X Y g :=
  congrArg _ (funext h)

lemma play_aid (X) :
    c.play X X (fun _ => aid _) = aid _ := by
  rw [← W.wire.map_aid, ← c.play_wire]
  exact c.congr _ _ _ _ fun i => by rw [AF.map_aid, AF.map_aid]

lemma play_neg (X Y) (f : Raw' X Y) :
    c.play X Y (fun i => -f i) = -c.play X Y f := by
  rw [← add_left_inj (c.play X Y f), neg_add_cancel,
      ← add_left_inj (c.play X Y f), zero_add, ← c.play_add, ← c.play_add]
  exact c.congr _ _ _ _ fun i => by rw [neg_add_cancel, zero_add]

section

section
variable {N Dn : Ac.{0}} [Abel Dn] [Depths Dn] [Measured Dn]

structure Pour (V : Wires N Dn) (F : N' → N) (r : ℝ) where
  raw (X Y : N') : Raw' X Y → V.Mat (F X) (F Y)
  one (X : N') :
    raw X X (fun i => aid ((P i).ob (atI i X))) = aid (V.wire (F X))
  seq (X Y Z : N') (f : Raw' X Y) (g : Raw' Y Z) :
    raw X Z (fun i => f i ≫ₐ g i) = raw X Y f ≫ₐ raw Y Z g
  add (X Y : N') (f g : Raw' X Y) :
    raw X Y (fun i => f i + g i) = raw X Y f + raw X Y g
  scale (X Y : N') (f : Raw' X Y) (d : ℝ) :
    V.crk d (raw X Y f) = W.crk d (c.play X Y f) * r

theorem clears : Shoes.Clears (fun {X Y} (f : W.Mat X Y) =>
    ∃ g, c.play X Y g = f) := by
  intro X Y f
  obtain ⟨a,b,ha,e⟩ := c.fraction X Y f
  exact ⟨_,ha,⟨a,rfl⟩,⟨b,e.symm⟩⟩

section

variable {D : Ac} {F G : (U.spool fun i => (P i).σ) → D} {X Y : (U.spool fun i => (P i).σ)}

theorem square (L : Shoes (fun X => W.wire X) F) (R : Shoes (fun X => W.wire X) G)
    (α : ∀ X, Mor (F X) (G X))
    (h : ∀ X Y f, L.send (c.play X Y f) ≫ₐ α Y = α X ≫ₐ R.send (c.play X Y f))
    (f : W.Mat X Y) :
    L.send f ≫ₐ α Y = α X ≫ₐ R.send f :=
  Shoes.square c.clears L R α (by rintro A B _ ⟨g,rfl⟩; exact h A B g) f

theorem same (L R : Shoes (fun X => W.wire X) F)
    (h : ∀ X Y f, L.send (c.play X Y f) = R.send (c.play X Y f))
    (f : W.Mat X Y) :
    L.send f = R.send f :=
  Shoes.same c.clears L R (by rintro A B _ ⟨g,rfl⟩; exact h A B g) f

end

namespace Pour
variable {c} {V : Wires N Dn} {F : (U.spool fun i => (P i).σ) → N} {r : ℝ} (q : c.Pour V F r)

theorem raw_neg (X Y : N') (f : Raw' X Y) :
    q.raw X Y (fun i => -f i) = -q.raw X Y f := by
  rw [← add_left_inj (q.raw X Y f), neg_add_cancel,
      ← add_left_inj (q.raw X Y f), zero_add, ← q.add, ← q.add]
  exact congrArg _ (funext fun i => by rw [neg_add_cancel, zero_add])

def sim : W.Sim V F r where
  Val {X Y} f g := ∃ a, c.play X Y a = f ∧ q.raw X Y a = g
  one X := ⟨_, c.play_aid X, q.one X⟩
  seq := by
    rintro X Y Z _ _ _ _ ⟨f,rfl,rfl⟩ ⟨g,rfl,rfl⟩
    exact ⟨_, c.play_seq X Y Z f g, q.seq X Y Z f g⟩
  add := by
    rintro X Y _ _ _ _ ⟨f,rfl,rfl⟩ ⟨g,rfl,rfl⟩
    exact ⟨_, c.play_add X Y f g, q.add X Y f g⟩
  neg := by
    rintro X Y _ _ ⟨f,rfl,rfl⟩
    exact ⟨_, c.play_neg X Y f, q.raw_neg X Y f⟩
  scale := by rintro X Y _ _ ⟨f,rfl,rfl⟩; exact q.scale X Y f
  clears := by
    intro X Y f
    obtain ⟨a,b,ha,e⟩ := c.fraction X Y f
    exact ⟨_,_,_,ha,⟨a,rfl,rfl⟩,⟨b,e.symm,rfl⟩⟩

def shoes : Shoes (fun X => W.wire X) (fun X => V.wire (F X)) :=
  q.sim.shoes

theorem send_raw (X Y : N') (f : Raw' X Y) :
    q.shoes.send (c.play X Y f) = q.raw X Y f :=
  q.sim.sent ⟨_,rfl,rfl⟩

theorem crk_send {X Y : N'} (f : W.Mat X Y) (d : ℝ) :
    V.crk d (q.shoes.send f) = W.crk d f * r :=
  q.sim.crk_send ..

end Pour
end

end

section

include c in
theorem rank_unit : W.rank (tUnit _) = 1 :=
  tendsto_nhds_unique (c.weight (tUnit _))
    (tendsto_const_nhds.congr fun i => (P i).σ.one.symm)

include c in
theorem rank_tensor (X Y : N') :
    W.rank (X ⊗ₒ Y) = W.rank X * W.rank Y :=
  tendsto_nhds_unique (c.weight (X ⊗ₒ Y))
    (((c.weight X).mul (c.weight Y)).congr
      fun i => ((P i).σ.mul ..).symm)

def whiskPour (Z : N') :
    c.Pour W (fun X => X ⊗ₒ Z) (W.rank Z) where
  raw X Y f := c.play _ _ fun i => (P i).active.wr (f i) (atI i Z)
  one X := by
    rw [← c.play_aid]
    exact c.congr _ _ _ _ fun i => (P i).active.wr_aid ..
  seq X Y T f g := by
    rw [← play_seq]
    exact c.congr _ _ _ _ fun i => (P i).active.wr_seq ..
  add X Y f g := by
    rw [← play_add]
    exact c.congr _ _ _ _ fun i => (P i).active.wr_add ..
  scale X Y f d := by
    apply tendsto_nhds_unique (c.cost _ _ _ _)
    refine ((c.cost X Y f d).mul (c.weight Z)).congr fun i => ?_
    rw [Catalog.cost_wr]

def whisk (Z : N') := (c.whiskPour Z).shoes

theorem whisk_raw (Z X Y : N') (f : Raw' X Y) :
    (c.whisk Z).send (c.play X Y f) =
      c.play _ _ fun i => (P i).active.wr (f i) (atI i Z) :=
  (c.whiskPour Z).send_raw X Y f

def active : Active W.wire where
  wr f Z := (c.whisk Z).send f
  wr_seq f g Z := (c.whisk Z).send_seq f g
  wr_add f g Z := (c.whisk Z).send_add f g
  wr_passive f Z := by
    rw [← c.play_wire, ← c.play_wire, whisk_raw]
    exact c.congr _ _ _ _ fun i => (P i).active.wr_passive ..
  wr_natural {X Y Z T} f g := by
    refine c.square (c.whisk Z) (c.whisk T)
      (fun A => W.wire.map (A ◁ₐ g)) ?_ f
    intro A B x
    rw [whisk_raw, whisk_raw, ← c.play_wire, ← c.play_wire,
        ← play_seq, ← play_seq]
    exact c.congr _ _ _ _ fun i =>
      (P i).active.wr_natural (x i) ((atI i).map g)
  wr_unit f := by
    refine c.square (c.whisk (tUnit _)) (Shoes.id _)
      (fun A => W.wire.map (tRUnit A).hom) ?_ f
    intro A B x
    simp only [Shoes.id]
    rw [whisk_raw, ← c.play_wire, ← c.play_wire, ← play_seq, ← play_seq]
    exact c.congr _ _ _ _ fun i => (P i).active.wr_unit (x i)
  wr_assoc f Y Z := by
    refine c.square
      ((c.whisk Y).comp ((c.whisk Z).reindex fun A => A ⊗ₒ Y))
      (c.whisk (Y ⊗ₒ Z))
      (fun A => W.wire.map (tAssoc A Y Z).hom) ?_ f
    intro A B x
    simp only [Shoes.comp, Shoes.reindex]
    rw [whisk_raw, whisk_raw, whisk_raw, ← c.play_wire, ← c.play_wire,
        ← play_seq, ← play_seq]
    exact c.congr _ _ _ _ fun i =>
      (P i).active.wr_assoc (x i) (atI i Y) (atI i Z)

theorem play_wr (X Y : N') (f : Raw' X Y) (Z : N') :
    c.active.wr (c.play X Y f) Z =
    c.play _ _ fun i => (P i).active.wr (f i) (atI i Z) :=
  c.whisk_raw ..

theorem play_wl (Z X Y : N') (f : Raw' X Y) :
    c.active.wl Z (c.play X Y f) =
    c.play _ _ fun i => (P i).active.wl (atI i Z) (f i) := by
  rw [Active.wl, play_wr, ← c.play_wire, ← c.play_wire, ← play_seq, ← play_seq]
  rfl

theorem crk_play_wr {X Y : N'} (f : W.Mat X Y) (Z : N') (d : ℝ) :
    W.crk d (c.active.wr f Z) = W.crk d f * W.rank Z :=
  (c.whiskPour Z).crk_send ..

end

section

def moveRawPour (m : ∀ i, (P i).S.Move) :
    c.Pour W (fun X => X) 1 where
  raw X Y f := c.play X Y fun i => (P i).stored.move (m i) (f i)
  one X := by
    rw [← c.play_aid]
    exact c.congr _ _ _ _ fun i => (P i).stored.move_aid ..
  seq X Y T f g := by
    rw [← play_seq]
    exact c.congr _ _ _ _ fun i => (P i).stored.move_seq ..
  add X Y f g := by
    rw [← play_add]
    exact c.congr _ _ _ _ fun i => (P i).stored.move_add ..
  scale X Y f d := by
    rw [mul_one]
    apply tendsto_nhds_unique (c.cost _ _ _ _)
    refine (c.cost X Y f d).congr fun i => ?_
    rw [Catalog.cost_move]

variable {X Y Z T : (U.spool fun i => (P i).σ)}
variable (m n : ∀ i, (P i).S.Move)

def moveRaw := (c.moveRawPour m).shoes

theorem moveRaw_raw (X Y : N') (f : Raw' X Y) :
    (c.moveRaw m).send (c.play X Y f) =
      c.play X Y fun i => (P i).stored.move (m i) (f i) :=
  (c.moveRawPour m).send_raw X Y f

theorem moveRaw_crk (f : W.Mat X Y) (d : ℝ) :
    W.crk d ((c.moveRaw m).send f) = W.crk d f :=
  ((c.moveRawPour m).crk_send ..).trans (mul_one _)

theorem moveRaw_congr (h : ∀ᶠ i in U.f, m i = n i) (f : W.Mat X Y) :
    (c.moveRaw m).send f = (c.moveRaw n).send f := by
  refine c.same _ _ ?_ f
  intro A B g
  rw [moveRaw_raw, moveRaw_raw]
  exact c.congr_ae _ _ _ _ (h.mono fun i hi => by rw [hi])

theorem moveRaw_wire (f : Mor X Y) :
    (c.moveRaw m).send (W.wire.map f) = W.wire.map f := by
  rw [← c.play_wire, moveRaw_raw]
  exact c.congr _ _ _ _ fun i => (P i).stored.move_passive ..

theorem moveRaw_one (f : W.Mat X Y) :
    (c.moveRaw (fun _ => 1)).send f = f := by
  refine c.same _ (Shoes.id _) ?_ f
  intro A B g
  simp only [moveRaw_raw, Shoes.id]
  exact c.congr _ _ _ _ fun i => (P i).stored.move_one ..

theorem moveRaw_mul (f : W.Mat X Y) :
    (c.moveRaw (fun i => m i * n i)).send f =
    (c.moveRaw m).send ((c.moveRaw n).send f) := by
  refine c.same _ ((c.moveRaw n).comp (c.moveRaw m)) ?_ f
  intro A B g
  simp only [Shoes.comp, moveRaw_raw]
  exact c.congr _ _ _ _ fun i => (P i).stored.move_mul ..

theorem moveRaw_wr (f : W.Mat X Y) (Z : N') :
    (c.moveRaw m).send (c.active.wr f Z) =
    c.active.wr ((c.moveRaw m).send f) Z := by
  let a := c.active.wrShoes Z
  refine c.same (a.comp ((c.moveRaw m).reindex fun X => X ⊗ₒ Z))
    ((c.moveRaw m).comp a) ?_ f
  intro A B g
  simp only [a, Active.wrShoes, Shoes.comp, Shoes.reindex, moveRaw_raw, play_wr]
  exact c.congr _ _ _ _ fun i => (P i).stored.move_wr ..

theorem moveRaw_commute
    (h : ∀ᶠ i in U.f, Disjoint ((P i).S.act (m i) ⊤) ((P i).S.act (n i) ⊤))
    (f : W.Mat X Y) (g : W.Mat Z T) :
    c.active.Commute ((c.moveRaw m).send f) ((c.moveRaw n).send g) := by
  refine c.active.commute_shoes c.clears _ _ ?_ f g
  rintro A B C D _ _ ⟨a,rfl⟩ ⟨b,rfl⟩
  simp only [moveRaw_raw, Active.Commute, play_wr, play_wl]
  rw [← play_seq, ← play_seq]
  exact c.congr_ae _ _ _ _ (h.mono fun i hi =>
    (P i).stored.commute_move hi (a i) (b i))

theorem moveRaw_induces (E : N') (s : Raw' E E)
    (h : ∀ᶠ i in U.f, (P i).stored.Induces (m i) (s i))
    (f : W.Mat X Y) :
    c.active.wr f E ≫ₐ c.active.wl Y (c.play E E s) =
    c.active.wl X (c.play E E s) ≫ₐ c.active.wr ((c.moveRaw m).send f) E := by
  let a := c.active.wrShoes E
  refine c.square a ((c.moveRaw m).comp a)
    (fun T => c.active.wl T (c.play E E s)) ?_ f
  intro A B g
  simp only [a, Active.wrShoes, Shoes.comp, moveRaw_raw, play_wr, play_wl]
  rw [← play_seq, ← play_seq]
  exact c.congr_ae _ _ _ _ (h.mono fun i hi => hi (g i))

def Support (r : ∀ i, (P i).S.Region) (f : W.Mat X Y) : Prop :=
  ∀ ⦃m n⦄, (∀ᶠ i in U.f, (P i).S.Agree (r i) (m i) (n i)) →
    (c.moveRaw m).send f = (c.moveRaw n).send f

theorem support_raw (X Y : N') (r : ∀ i, (P i).S.Region) (f : Raw' X Y)
    (h : ∀ᶠ i in U.f, (P i).stored.Supports (r i) (f i)) :
    c.Support r (c.play X Y f) := by
  intro m n e
  rw [moveRaw_raw, moveRaw_raw]
  exact c.congr_ae _ _ _ _ ((h.and e).mono fun i hi => hi.1 hi.2)

theorem support_tiny (f : W.Mat X Y) :
    ∃ r, (∀ i, (P i).S.Tiny (r i)) ∧ c.Support r f := by
  obtain ⟨a,b,ha,eq⟩ := c.fraction X Y f
  choose r hr h using fun i => (P i).stored.exists_tiny (a i)
  choose s hs k using fun i => (P i).stored.exists_tiny (b i)
  refine ⟨fun i => r i ⊔ s i, fun i => (hr i).sup (hs i), ?_⟩
  intro m n e
  have hm := c.support_raw X X _ a
    (.of_forall fun i => (h i).mono le_sup_left) e
  have hn := c.support_raw X Y _ b
    (.of_forall fun i => (k i).mono le_sup_right) e
  rw [← eq, Shoes.send_seq, Shoes.send_seq, hm] at hn
  exact ((c.moveRaw n).sends_iso ha).cancel_left.mp hn

theorem play_iso (X Y : N') (f : Raw' X Y)
    (h : ∀ᶠ i in U.f, (f i).IsIso) :
    (c.play X Y f).IsIso := by
  have hinv : ∀ᶠ i in U.f, ∃ g, f i ≫ₐ g = aid _ ∧ g ≫ₐ f i = aid _ :=
    h.mono fun i hi => ⟨hi.iso.inv, hi.iso.hom_inv, hi.iso.inv_hom⟩
  obtain ⟨g,hg⟩ := U.eventually_exists.mp hinv
  refine ⟨c.play Y X g, ?_, ?_⟩
  · rw [← play_seq, ← play_aid]
    exact c.congr_ae _ _ _ _ (hg.mono fun i hi => hi.1)
  · rw [← play_seq, ← play_aid]
    exact c.congr_ae _ _ _ _ (hg.mono fun i hi => hi.2)

theorem moveRaw_inner (r : ∀ i, (P i).S.Region)
    (hr : ∀ᶠ i in U.f, (P i).S.Tiny (r i))
    (hm : ∀ᶠ i in U.f, (P i).S.Agree (r i)ᶜ (m i) 1) :
    ∃ u : IsoA (W.wire (tUnit _)) (W.wire (tUnit _)),
      c.Support r u.hom ∧
      ∀ {X Y} (f : W.Mat X Y),
      c.active.wr f (tUnit _) ≫ₐ c.active.wl Y u.hom =
      c.active.wl X u.hom ≫ₐ c.active.wr ((c.moveRaw m).send f) (tUnit _) := by
  have h : ∀ᶠ i in U.f, ∃ s : (P i).Mat (tUnit _) (tUnit _), s.IsIso ∧
      (P i).stored.Supports (r i) s ∧ (P i).stored.Induces (m i) s := by
    filter_upwards [hr,hm] with i hi ki
    obtain ⟨e,a,b⟩ := (P i).stored.exists_induces hi ki
    exact ⟨_,e.hom_isIso,a,b⟩
  obtain ⟨s,hs⟩ := U.eventually_exists.mp h
  let E := tUnit (N')
  exact ⟨(c.play_iso E E s (hs.mono fun i hi => hi.1)).iso,
    c.support_raw E E r s (hs.mono fun i hi => hi.2.1),
    fun f => c.moveRaw_induces m E s (hs.mono fun i hi => hi.2.2) f⟩

end

section

variable {X Y : (U.spool fun i => (P i).σ)}

def move0 (m : (SS).Move) (f : W.Mat X Y) : W.Mat X Y :=
  (c.moveRaw (U.cls_surjective m).choose).send f

lemma move0_cls (m : ∀ i, (P i).S.Move) (f : W.Mat X Y) :
    c.move0 (U.cls m) f = (c.moveRaw m).send f :=
  c.moveRaw_congr _ _ (U.cls_eq.mp (U.cls_surjective _).choose_spec) f

lemma move0_support {r} {f : W.Mat X Y} (h : c.Support r f)
    {m n} (e : (SS).Agree (U.cls r) m n) :
    c.move0 m f = c.move0 n f := by
  obtain ⟨m,rfl⟩ := U.cls_surjective m
  obtain ⟨n,rfl⟩ := U.cls_surjective n
  rw [move0_cls, move0_cls]
  exact h ((U.store_agree ..).mp e)

def stored : Stored SS c.active where
  move m _ _ f := c.move0 m f
  move_one f := (c.move0_cls (fun _ => 1) _).trans (c.moveRaw_one f)
  move_mul m n := by
    intro _ _ f
    obtain ⟨m,rfl⟩ := U.cls_surjective m
    obtain ⟨n,rfl⟩ := U.cls_surjective n
    rw [move0_cls, move0_cls, ← moveRaw_mul]
    exact c.move0_cls ..
  move_passive m _ _ f := c.moveRaw_wire _ f
  move_seq m _ _ _ f g := Shoes.send_seq _ f g
  move_add m _ _ f g := Shoes.send_add _ f g
  move_wr m _ _ f Z := c.moveRaw_wr _ f Z
  exists_tiny' f := by
    obtain ⟨r,hr,h⟩ := c.support_tiny f
    exact ⟨U.cls r, (U.store_tiny ..).mpr (.of_forall hr), fun e => c.move0_support h e⟩
  commute_move {m n} hd := by
    intro _ _ _ _ f g
    obtain ⟨m,rfl⟩ := U.cls_surjective m
    obtain ⟨n,rfl⟩ := U.cls_surjective n
    rw [move0_cls, move0_cls]
    exact c.moveRaw_commute m n ((U.cls_disjoint ..).mp hd) f g
  inner' {r} hr := by
    intro m hm
    obtain ⟨r,rfl⟩ := U.cls_surjective r
    obtain ⟨m,rfl⟩ := U.cls_surjective m
    obtain ⟨u,hu,h⟩ := c.moveRaw_inner m r
      ((U.store_tiny ..).mp hr) ((U.store_agree ..).mp hm)
    exact ⟨u, fun e => c.move0_support hu e, fun f => by rw [move0_cls]; exact h f⟩

lemma stored_support (X Y : N') (r : ∀ i, (P i).S.Region) (f : Raw' X Y)
    (h : ∀ᶠ i in U.f, (P i).stored.Supports (r i) (f i)) :
    c.stored.Supports (U.cls r) (c.play X Y f) :=
  fun _ _ e => c.move0_support (c.support_raw X Y r f h) e

lemma stored_handle (E : N') (t : ∀ i, (P i).S.Region)
    (s : Raw' E E)
    (h : ∀ᶠ i in U.f, (P i).stored.IsHandle (t i) (s i)) :
    c.stored.IsHandle (U.cls t) (c.play E E s) := by
  refine c.stored.handle_of_clearing c.clears
    (c.stored_support _ _ _ _ (h.mono fun i hi => hi.supports)) ?_ ?_
  · rw [← play_seq, ← play_aid]
    exact c.congr_ae _ _ _ _ (h.mono fun i hi => hi.invol)
  rintro X Y _ ⟨f,rfl⟩
  rw [play_wr, play_wl, play_wl, ← play_seq, ← play_seq]
  exact c.stored_support _ _ (fun i => (t i)ᶜ) _ (h.mono fun i hi => hi.release (f i))

def sprint : W.Sprint SS where
  active := c.active
  stored := c.stored
  rank_unit := c.rank_unit
  rank_tensor := c.rank_tensor
  crk_wr := c.crk_play_wr
  crk_move _ _ _ f d := c.moveRaw_crk _ f d

variable [W.Rich]

local notation "run" => Wires.Sprint.run c.sprint

lemma handles : (run).HasHandles := by
  intro t ht
  obtain ⟨t,rfl,ht0⟩ := U.store_tiny_lift _ ht
  choose E hE s hs using fun i => (P i).handles (t i) (ht0 i)
  let e := (⟨Ac.piObj E, 1,.of_forall fun i => (hE i).le⟩ : N')
  refine ⟨e, ?_, _, c.stored_handle e t s (.of_forall hs)⟩
  exact tendsto_nhds_unique (c.weight e)
    (tendsto_const_nhds.congr fun i => (hE i).symm)

end

public theorem build [W.Rich] : ∃ R, c.Plays R :=
  let R := c.sprint.run
  have mv (m : ∀ i, (P i).S.Move) {X Y} (f : W.Mat X Y) :
      R.stored.move (U.cls m) f = (c.moveRaw m).send f := c.move0_cls ..
  ⟨R, {
    wh := c.play_wr
    move m X Y f := (mv _ _).trans (c.moveRaw_raw m X Y f)
    handles := c.handles
    handle := c.stored_handle
    induces X m s h := by
      intro _ _ f
      rw [mv]
      exact c.moveRaw_induces m X s h f
  }⟩

end Chart
end Catalog
end OAI.CategoryTheory.Langlands
