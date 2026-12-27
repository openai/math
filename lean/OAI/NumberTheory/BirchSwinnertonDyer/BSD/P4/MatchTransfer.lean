module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Tune
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Station.Works

/-!
# Transport of calibrated operations

We may construct the integral lift at one full corner by restricting
both words to a slot and then changing the words there, in parallel,
by operators having the same matrix. We need the result already for
the new pair. We also need the target composite (restriction ≫ change)
to be split mono. Or several such tests, jointly split.

Indeed on sensors this construction gives the desired operation followed
by this target composite. Thus inserting the splitting after that
produces a lift of the sensor operation.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.Link

open _root_.CategoryTheory CategoryTheory

variable {E H : Type*} [Category* E] [Category* H] {L : E ⥤ H}
  {X Y Z : E} {A B D : H} {x : Link L X A} {y : Link L Y B} {z : Link L Z D}

def wire (x : Link L X A) (y : Link L Y B) (u : A ⟶ B) : L.obj X ⟶ L.obj Y :=
  x.iso.hom ≫ u ≫ y.iso.inv

lemma reads_wire {u : A ⟶ B} {f : X ⟶ Y} (e : L.map f = x.wire y u) :
    x.Reads y f u :=
  ⟨by simp [wire,e]⟩

lemma wire_post {u : A ⟶ B} {v : B ⟶ D} {f : X ⟶ Z} {g : Y ⟶ Z}
    (hf : x.Reads z f (u ≫ v)) (hg : y.Reads z g v) :
    L.map f = x.wire y u ≫ L.map g := by
  unfold wire
  rw [← cancel_mono z.iso.hom,hf.comm,Category.assoc,hg.comm]
  simp

end BSD.P4.Link

namespace BSD.P4.Active

open P2 P3 SharedCat Log Probe _root_.CategoryTheory CategoryTheory Limits
open SliceR Mask.Test

variable {C : Context} {W : WX C} {i : W.α}
  {U : C.R.sat.C} {A : Finset ℝ} {t : Mask.Test C.R A U}
  (a : Active t W i)


variable {x x' y y' : Word W} {ps qs : List (Cut W.T)} {d e : W.T}
  {Z Z' : Obj (SliceR U)}

abbrev pitch (m : Paired t W i x y) (h : Match t W i d e) (b : Power) :=
  (aerial i U b (a.valid x) d).wire (aerial i U b (a.valid y) e) ((a.beam.air m b).Γ.app _ _ (h.small b))

def Receipt (m : Paired t W i x y) (h : Match t W i d e) (g : panel W i U y e ⟶ Z) : Prop :=
  ∃ f : panel W i U x d ⟶ Z, ∀ b,
    (drop U b).map f = a.pitch m h b ≫ (drop U b).map g

variable {a} {m : Paired t W i x y}

namespace Receipt

variable {h : Match t W i d e} {g : panel W i U y e ⟶ Z}

lemma post (r : a.Receipt m h g) (w : Z ⟶ Z') : a.Receipt m h (g ≫ w) := by
  obtain ⟨f,hf⟩ := r
  exact ⟨f ≫ w,fun b => by rw [Functor.map_comp,hf,Functor.map_comp,Category.assoc]⟩

lemma sum {ι : Type*} [Fintype ι] {g : ι → (panel W i U y e ⟶ Z)}
    (r : ∀ j, a.Receipt m h (g j)) : a.Receipt m h (∑ j, g j) := by
  choose f hf using r
  exact ⟨∑ j, f j, fun b => by simp only [Functor.map_sum,hf,Preadditive.comp_sum]⟩

lemma signal (r : a.Receipt m h (𝟙 _)) :
    ∃ f, a.Broadcast m h f := by
  obtain ⟨f,hf⟩ := r
  exact ⟨f,fun b => Link.reads_wire (by simpa only [Functor.map_id,Category.comp_id] using! hf b)⟩

lemma split (r : a.Receipt m h g) (s : IsSplitMono g) :
    ∃ f, a.Broadcast m h f :=
  signal (by simpa using r.post (retraction g))

end Receipt

section
variable (i U)

abbrev tap (x : Word W) (ps : List (Cut W.T)) (d : W.T) :
    panel W i U x d ⟶ deck i U x ps d :=
  (Filter W U i).map ((Γmap (QSlot.π _ ps)).app d)

abbrev tapSmall (b : Power) (x : Word W) (ps : List (Cut W.T)) (d : W.T) :
    (Fr U (sensor W i b)).obj
      ((Γ ((sensor W i b).X (x i))).obj (tw W i b d)) ⟶ dials i U b x ps d :=
  (Fr U (sensor W i b)).map
    ((Γmap (QSlot.π ((sensor W i b).X (x i)) (sl W i b ps))).app _)

end

variable (a) in
lemma tap_reads (sx : W.station.Slot ps x) (d : W.T) (b : Power) :
    (aerial i U b (a.valid x) d).Reads (antenna i U b sx d)
      (tap i U x ps d) (tapSmall i U b x ps d) :=
  (radio W i U b).atSec_nat _ _
    ((W.station.scan sx.valid).natRel_π sx.reg sx.regSense _) d

section
variable (i U)

abbrev mount (d : W.T) :=
  (evaluation W.T _).obj d ⋙ sections W.I _ ⋙ Filter W U i

end

variable {k l : Gate W.b W.I}
  {f : ∀ j, WOp (x j) (x' j)} {g : ∀ j, WOp (y j) (y' j)} (pulse : a.Pulse)

include pulse

/-- A restriction-transport test gives receipt on its target. -/
theorem receipt
    (m : Paired t W i x y) {m' : Paired t W i x' y'} (known : a.Heard m')
    (hf : W.station.Works k 0 f) (hg : W.station.Works l 0 g)
    (par : (k.key i).Parallel (l.key i))
    (mat : ∀ p z, HEq ((f i).mat p z) ((g i).mat p z))
    (h : Corner t W i (k.cuts W.dial) (l.cuts W.dial) d e) :
    a.Receipt m h.top (tap i U y (l.cuts W.dial) e ≫
      (mount i U e).map (W.station.eval0 _ g)) := by
  obtain ⟨op,tp⟩ := known
  refine ⟨tap i U x (k.cuts W.dial) d ≫ ((mount i U d).map (W.station.eval0 _ f) ≫
    (op.qslot _ _).Γ.app d e h), fun b => ?_⟩
  have F := hf.horizontal (i := i) b.p
  have G := hg.horizontal (i := i) b.p
  have hd := (add_zero d).le
  have he := (add_zero e).le
  refine Link.wire_post ?_ ((a.tap_reads hg.has.src e b).comp (G.reads U b he))
  have q : tapSmall i U b x _ d ≫ a.beam.play m h b =
      (a.beam.air m b).Γ.app _ _ (h.top.small b) ≫ tapSmall i U b y _ e :=
    (a.beam.air m b).π_qslot_Γ _ _ _ _ (h.small b)
  erw [← Category.assoc _ _ (G.beep U b he), ← q, Category.assoc, ← pulse b m m' F G par (mat _) h h hd he]
  exact (a.tap_reads hf.has.src d b).comp
    ((F.reads U b hd).comp (tp.reads hf.has.tgt hg.has.tgt h b))

theorem receiptX
    (m : Paired t W i x y) {m' : Paired t W i x' y'} (known : a.Heard m')
    (hf : W.station.Works .glob 0 f) (hg : W.station.Works .glob 0 g)
    (mat : ∀ p z, HEq ((f i).mat p z) ((g i).mat p z))
    (h : Match t W i d e) :
    a.Receipt m h ((mount i U e).map (W.station.evalX0 g)) := by
  have r := receipt pulse m known hf hg .glob mat (Corners.nil h)
  have eq : tap i U y ((Gate.glob ..).cuts W.dial) e = 𝟙 (panel W i U y e) :=
    (mount i U e).map_id _
  erw [eq,Category.id_comp] at r
  exact r

theorem via_rows {ι : Type*} [Fintype ι]
    (m : Paired t W i x y) {m' : Paired t W i x' y'} (known : a.Heard m')
    {f : ι → ∀ j, WOp (x j) (x' j)} {g : ι → ∀ j, WOp (y j) (y' j)}
    (hf : ∀ j, W.station.Works .glob 0 (f j))
    (hg : ∀ j, W.station.Works .glob 0 (g j))
    (mat : ∀ j p z, HEq ((f j i).mat p z) ((g j i).mat p z))
    (r : ι → (W.station.X y' ⟶ W.station.X y))
    (split : ∑ j, W.station.evalX0 (g j) ≫ r j = 𝟙 _) :
    a.Heard m := by
  apply heard_high
  intro d e h _ _
  apply Receipt.signal
  let M := mount i U e
  have s : ∑ j, M.map (W.station.evalX0 (g j)) ≫ M.map (r j) = 𝟙 _ := by
    simp only [← M.map_comp, ← M.map_sum, split, M.map_id]
  erw [← s]
  exact Receipt.sum fun j => (receiptX pulse m known (hf j) (hg j) (mat j) h).post _

theorem via_weave [W.station.Standard]
    (m : Paired t W i x y) {m' : Paired t W i x' y'} (known : a.Heard m')
    (f : ∀ j, WW.Weave (x j) (x' j)) (g : ∀ j, WW.Weave (y j) (y' j))
    (mat : ∀ p : Nat.Primes,
      HEq ((f i).mat.castInt ℤ_[p]) ((g i).mat.castInt ℤ_[p])) :
    a.Heard m := by
  have hf := W.station.weave (a.valid x) (a.valid x') f
  have hg := W.station.weave (a.valid y) (a.valid y') g
  let j := W.station.weaveIso (a.valid y) (a.valid y') g
  refine via_rows pulse (ι := Unit) m known (fun _ => hf) (fun _ => hg)
    (fun _ p z => by simpa only [WOp.mat_weave] using mat p)
    (fun _ => j.inv) ?_
  rw [Fintype.sum_unique]
  exact j.hom_inv_id

end BSD.P4.Active

end OAI.NumberTheory.BirchSwinnertonDyer
