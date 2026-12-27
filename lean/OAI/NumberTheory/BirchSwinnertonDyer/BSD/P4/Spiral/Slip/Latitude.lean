module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spiral.Slip.Bearing
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.StationEval
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Engrave
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spiral.Low
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin.Whorl
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Marking.Pigment

/-!
# Low-degree readings

With station evaluation, the first two components of the axis comparison
read the actual low-degree samples of homogeneous ambient cochains at
the singleton and edge tests.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Opposite
namespace BSD.P4.Spiral.Slip

open Common P3.Raw SharedCat Reverb Shore Pin

variable {S : Finset Nat.Primes} (s : Slip S)
  (B : Basin) (x : Guarded S)
  {p : Nat.Primes} (hp : p ∈ S)
  {Y : Primary} (y : Entry S Y) (n : ℕ)

lemma tip_card :
    (s.wheel B x (tip P₀)).val.face.card = 0+1 :=
  (Finset.card_map B.axis).trans (by rw [tip_face, Finset.card_singleton])

lemma edge_card (i : Rope.Center 2) :
    (s.wheel B x (edge P₀ i)).val.face.card = 1+1 :=
  (Finset.card_map B.axis).trans (by rw [edge_face]; decide)

lemma vertices_edge (i : Rope.Center 2) :
    FaceRead.vertices _ (s.edge_card B x i) = ![B.axis 1,B.axis 0] := by
  refine FaceRead.vertices_unique _ _ (fun k => ?_) ?_
  · change ![_,_] k ∈ (edge P₀ i).val.face.map B.axis
    rw [edge_face]
    fin_cases k <;> simp
  · intro i j h
    fin_cases i <;> fin_cases j <;> try exact (by decide : ¬_ ) h |>.elim
    exact B.mono Nat.zero_lt_one

/-- Actual label evaluation in the berth. -/
abbrev aperture (a : Rope.Test P₀) (l : Paint → (Y.obj.floe p n).obj) :
    (paper B).paper p n ⟶ (s.mast B x p y n).obj a :=
  (paper B).engrave (s.wheel B x a) Y 0 p n l ≫
    s.leg p (((paper B).valid (s.wheel B x a).valid).shore Y) 0 (op n)

abbrev Film (j : ℕ) :=
  (flake p n).obj ⟶ (s.stop hp y n).ambient.X j

variable {j : ℕ}

/-- Label read on this test. -/
def dye (z : s.Film hp y n j) (a : Rope.Test P₀)
    (h : (s.wheel B x a).val.face.card = j+1)
    (t : Paint) : (Y.obj.floe p n).obj :=
  (s.stop hp y n).listen (s.wheel B x a).val.face (s.wheel B x a).val.root (FaceRead.vertices _ h)
    t (z (first p n))

lemma read_beam (z : s.Film hp y n j) (a : Rope.Test P₀)
    (h : (s.wheel B x a).val.face.card = j+1) :
    (paper B).W.map z ≫
      (s.stop hp y n).read (paper B) (s.wheel B x a) (FaceRead.vertices _ h) (FaceRead.mem _ h) ≫
      s.beam B x hp y n a =
      s.aperture B x y n a (s.dye B x hp y n z a h) := by
  let c := s.wheel B x a
  let f := (s.stop hp y n).listen c.val.face c.val.root (FaceRead.vertices _ h)
  have hf := (s.stop hp y n).label_listen c.val.root_mem (FaceRead.mem _ h)
  have hr : (s.stop hp y n).read (paper B) c (FaceRead.vertices _ h) (FaceRead.mem _ h) =
      (paper B).emit c (Y.obj.floe p n) f :=
    (s.stop hp y n).read_force rfl _ _ _ _
  have he : (paper B).print c Y.obj p n (s.dye B x hp y n z a h) =
      (paper B).emit c (Y.obj.floe p n) (fun t => z ≫ f t) :=
    (paper B).print_eq_emit c (fun k => hf _) (hf _) (fun _ _ => rfl)
  rw [hr, aperture, Sheet.engrave]
  erw [← Category.assoc, (paper B).map_emit _ _ hf, he]
  rw [Category.assoc]
  exact congrArg (_ ≫ ·) (s.enter_leg (paper B) c Y p 0 n).symm

abbrev wick (p : Nat.Primes) := lamp p (paper B).W
abbrev screen (p : Nat.Primes) (n : ℕ) : wick B p ⟶ (paper B).paper p n :=
  lamp.π p (paper B).W n

section

abbrev signalAt (z : s.Film hp y n j) :
    Pro.const.obj (wick B p) ⟶
      Pro.const.obj (((Splice.air _).obj (s.spars B x p y n)).X j) :=
  Pro.const.map (screen B p n) ≫ Pro.const.map ((paper B).W.map z) ≫
    (s.bearing B x hp y n).showMap.f j

open P3.Paired in
private lemma edgeTo_pull {P : Rope.Config} {A : Type*} [Category* A]
    [Preadditive A] [HasBinaryBiproducts A]
    {X Y : Rope.Sys P A} {R : ℤ → A}
    (L : Rope.Lines Y R) (e : X ≅ Y) (i) :
    edgeTo (L.pull e) i = e.hom.app _ ≫ edgeTo L i := by
  have h := (L.pull_inter e).read (Rope.program P) (std _) (std _) 2 i
  rw [BinSum.map_id,Category.comp_id,read_hear,read_hear] at h
  exact h

private lemma stitch {C : Type*} [Category* C]
    {A B D E G H : C} (f : A ⟶ B) (g : B ⟶ D) (t : D ⟶ E)
    (b : E ⟶ G) {c : E ⟶ H} {d : G ⟶ H} {r : B ⟶ G}
    (e : c = b ≫ d) (k : g ≫ t ≫ b = r) :
    f ≫ g ≫ t ≫ c = (f ≫ r) ≫ d := by
  rw [e, ← k]
  simp only [Category.assoc]

lemma tip_eq (z : s.Film hp y n 0) :
    s.signalAt B x hp y n z =
      Pro.const.map ((screen B p n ≫
        s.aperture B x y n (tip P₀) (s.dye B x hp y n z _ (s.tip_card B x))) ≫
        tipTo (s.cables B x p y n)) := by
  erw [signalAt,Keel.Ship.Weave.vertex,← Functor.map_comp,← Functor.map_comp]
  refine congrArg _ (stitch _ _ _ (s.beam B x hp y n (tip P₀)) ?_
    (s.read_beam B x hp y n z (tip P₀) (s.tip_card B x)))
  erw [tipTo,s.emits,Category.assoc]

lemma edge_eq (z : s.Film hp y n 1) :
    s.signalAt B x hp y n z =
      Pro.const.map (∑ i, (screen B p n ≫
        s.aperture B x y n (edge P₀ i) (s.dye B x hp y n z _ (s.edge_card B x i))) ≫
        edgeTo (s.cables B x p y n) i) := by
  erw [signalAt,Keel.Ship.Weave.chord,← Functor.map_comp,← Functor.map_comp,
    Preadditive.comp_sum,Preadditive.comp_sum]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => stitch _ _ _
    (s.beam B x hp y n (edge P₀ i)) ?_
    (s.read_beam B x hp y n z _ (s.edge_card B x i)))
  exact edgeTo_pull (s.cables B x p y n) (s.brace B x hp y n) i

end

/-! ### Laurent samples -/

variable (v : Place ℚ)

abbrev chart (Y : Primary) (p : Nat.Primes) (v : Place ℚ) :=
  (Y.obj.rep p).res v.loc

abbrev castLight (z : (chart Y p v).Amb v.loc j) :
    (place v).Film hp y n j :=
  redAmb (chart Y p v) v.loc z n

/-- A local paint coefficient is literally the global Galois action at the
root on the sample, then reduction. -/
lemma dye_red (z : (chart Y p v).Amb v.loc j) (a : Rope.Test P₀)
    (h : ((place v).wheel B x a).val.face.card = j+1) (t : Paint) :
    (place v).dye B x hp y n (castLight hp y n v z) a h t =
      ModPow.mk p n ((Y.obj.rep p).ρ (t ((place v).wheel B x a).val.root)
        (z.1 (t ∘ FaceRead.vertices _ h))) := by
  rw [dye]
  erw [((place v).stop hp y n).listen_tags
    ((place v).wheel B x a).val.root_mem (FaceRead.mem _ h) (ratLaur_tags v _ t)]
  erw [castLight, redAmb_one]; rfl

end BSD.P4.Spiral.Slip

/-! ## Marks and probes -/

namespace BSD.P4.Spiral.Slip

open Common P3.Raw SharedCat Reverb Shore Reflex

variable {S : Finset Nat.Primes} (B : Basin) (x : Guarded S)
  {p : Nat.Primes} (hp : p ∈ S) {Y : Primary}

section Betti
open Wide P2 Sound

variable (M : Marking Y)

section

variable {C : Context} (D : Sheet C) (a : P3.Raw.Wheel C (.laur arch))

lemma inkFrost_beta (q p n) :
    let h := D.valid a.valid
    let X := h.shore M.E
    M.inkFrost D a.val q p n ≫ ((X.portTest p (op n)).beta q).mapL =
      ((heartCurrents C.R p).hom.app D.lamp).app (op n) ≫
      ((currents C.R p).map (M.inkB D h)).app (op n) ≫
      (X.bettiTrim p (op n)).hom := by
  intro h X
  erw [X.heart_bettiTrim p _ _ (M.inkB_mat D h) (op n)]
  have eq : (M.inkAt D (D.ribbon a.val) q).map (X.port.beta q) =
      M.ink D (D.ribbon a.val) :=
    M.inkAt_betti D h q
  erw [← eq, Band.Local.map_push, Band.Local.map_toLaurent]
  rfl

abbrev day (p n) (t : Paint) := M.pinPigment p n (t a.val.root)

lemma day_leg (q p n) :
    let h := D.valid a.valid
    let X := h.shore M.E
    D.engrave a M.E q p n (day M a p n) ≫ (betti (S := S)).leg p X q (op n) =
      (lkAt D p (op n)).hom ≫ ((currents C.R p).map (M.inkB D h)).app (op n) := by
  intro h X
  rw [← cancel_mono (X.bettiTrim p (op n)).hom]
  unfold day
  erw [M.engrave_pigment, lkAt_hom]
  change (((D.litAt _).hom ≫ M.inkFrost D a.val q p n) ≫
    (X.waveι p arch q).app (op n) ≫ (X.waveToBetti p).app (op n)) ≫ _ = _
  erw [Category.assoc, Category.assoc ((X.waveι _ _ _).app (op n)),
    waveι_waveToBetti, Category.assoc, inkFrost_beta]
  erw [Category.assoc, Category.assoc, ← streamCore_hom]
  rfl

end

private lemma inrLift {C : Type*} [Category* C] [Abelian C]
    {A G H I J U V : C} (u : BinSum G H) (v : BinSum I J)
    {a : A ⟶ H} {j : H ⟶ J} {b : A ⟶ U} {c : U ⟶ V} {d : V ⟶ J}
    (i : G ⟶ I) (e : a ≫ j = b ≫ c ≫ d) :
    (a ≫ u.inr) ≫ u.map v i j = b ≫ c ≫ d ≫ v.inr := by
  rw [Category.assoc, BinSum.inr_map, ← Category.assoc, e, Category.assoc, Category.assoc]

variable (p) in
lemma whorl_π (n : ℕ) :
    B.whorl p M ≫ (Splice.Sweep.π (op n) (B.bettiTower M.E p)).f 0 =
      screen B p n ≫ (lkAt (paper B) p (op n)).hom ≫
        ((currents B.R p).map (B.whorlArrow M)).app (op n) ≫ biprod.inr := by
  let F := currents B.R p
  have h : (B.whorlLane p M) ≫ limit.π (F.obj (B.lane M.E 1).B) (op n) =
      screen B p n ≫ (lkAt (paper B) p (op n)).hom ≫
        ((currents B.R p).map (B.whorlArrow M)).app (op n) :=
    (Category.assoc ..).trans (lk_map_π (paper B) p
      ((Depth.RCat.up _ (Depth.Regime.L_le _)).map (B.whorlArrow M)) (op n))
  rw [Splice.Sweep.π_f]
  exact inrLift _ _ _ h

variable (y : Entry S M.E) (n : ℕ)

abbrev morning : betti.Film hp y n 0 :=
  castLight hp y n arch (M.aural p)

lemma dye_morning (a : Rope.Test P₀)
    (h : (betti.wheel B x a).val.face.card = 0+1) :
    betti.dye B x hp y n (morning hp M y n) a h =
      day M (betti.wheel B x a) p n :=
  funext fun t => dye_red B x hp y n arch (M.aural p) a h t

private lemma concatenated {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D)
    {A G H I J K : C}
    (f : A ⟶ G) (g : G ⟶ H) (h : H ⟶ I) (j : I ⟶ J) (k : J ⟶ K)
    {t : G ⟶ I} {v : H ⟶ J} (l : t = g ≫ h) (m : v = h ≫ j) :
    F.map ((f ≫ t) ≫ j ≫ k) = F.map (f ≫ g ≫ v ≫ k) := by
  simp only [l,m,Category.assoc]

lemma sunrise :
    betti.signalAt B x hp y n (morning hp M y n) =
      Pro.const.map (B.whorl p M ≫ (Splice.Sweep.π (op n) (B.bettiTower M.E p)).f 0) := by
  rw [tip_eq, dye_morning]
  erw [whorl_π]
  let a := betti.wheel B x (tip P₀)
  let z := M.inkB (paper B) (B.rock_valid (shoreTip B))
  let F := currents B.R p
  have h : betti.aperture B x y n (tip P₀) (day M a p n) =
      (lkAt (paper B) p (op n)).hom ≫ (F.map z).app (op n) :=
    day_leg (S := S) M (paper B) a 0 p n
  let w := (float B M.E).betti
  exact concatenated Pro.const (screen B p n) (lkAt (paper B) p (op n)).hom
    ((F.map z).app (op n)) ((F.map w).app (op n))
    (biprod.inr : _ ⟶ ((B.bettiTower M.E p).R 0).obj (op n) ⊞ _)
    h (NatTrans.congr_app (F.map_comp z w) (op n))

end Betti

section Finite

abbrev localSlip (S : Finset Nat.Primes) (p : Nat.Primes) : Slip S :=
  .place (.finite p)

variable (y : Entry S Y) (n : ℕ) (s : Springlet (Y.obj.localRep p))

abbrev evening : (localSlip S p).Film hp y n 1 :=
  castLight hp y n (.finite p) s.aural

lemma dye_evening (i : Rope.Center 2) :
    (localSlip S p).dye B x hp y n (evening hp y n s) _ ((localSlip S p).edge_card B x i) =
      paintVal Y s n (shoreEdge B i).val.root (B.axis 0) (B.axis 1) := by
  funext t
  erw [dye_red B x hp y n (.finite p) s.aural, vertices_edge]
  have e : t ∘ ![B.axis 1,B.axis 0] = ![t (B.axis 1), t (B.axis 0)] := by
    ext j : 1; fin_cases j <;> rfl
  rw [e]
  rfl

lemma sunset :
    (localSlip S p).signalAt B x hp y n (evening hp y n s) =
      Pro.const.map (∑ i, drizzle B Y s n i ≫ edgeTo (cords B Y p n) i) := by
  rw [edge_eq]
  exact congrArg
    (fun d : Rope.Center 2 → Paint → (Y.obj.floe p n).obj =>
      Pro.const.map (∑ i, (screen B p n ≫
        (localSlip S p).aperture B x y n (edge P₀ i) (d i)) ≫ edgeTo (cords B Y p n) i))
    (funext (dye_evening B x hp y n s))

end Finite
end BSD.P4.Spiral.Slip

end OAI.NumberTheory.BirchSwinnertonDyer
