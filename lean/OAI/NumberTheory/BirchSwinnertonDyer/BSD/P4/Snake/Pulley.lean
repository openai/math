module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.Escalator
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.Reel
public import OAI.NumberTheory.BirchSwinnertonDyer.FiberKernel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.TailBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.StdD
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.IsSES.ExactPairMore
import OAI.NumberTheory.BirchSwinnertonDyer.LongExact

/-!
# Pulley for evaluation stages

* A fixed final arrow A→B (ultimately, final tip → paired face-total),
  with tail on B.
* A stage at height v has a filtered arrow X→Y and a square from the
  final arrow. The leg B→Y vanishes on the fixed cutoff of B after
  passing to any remainder at index ≤ v+1.
* Hence we map the obstruction—fiber of A→B projected off the cutoff—to
  the fiber at any such remainder.
* If the map vanishes in derived at height v (`Clear`), we can lift the
  corresponding map at v+1 into the fiber at the graded piece. A stage
  comparison vanishing here allows to climb one step, i.e., deduce
  cleanness of a stage of height v+1.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat
open _root_.CochainComplex CochainComplex CochainComplex.mappingFiber


namespace BSD.P4.Snake.Pulley

variable {C : Type*} [Category* C] [Abelian C]

section
variable {X Y : C} (S : Tail X)

def peel (i : ℤ) : S.R (i+1) ⟶ S.R i :=
  (S.row (i+1)).desc (S.π i) (by
    rw [← S.weak_inc (show i ≤ i+1 by omega), Category.assoc, (S.row i).zero, comp_zero])

@[reassoc] lemma π_peel (i) :
    S.π (i+1) ≫ peel S i = S.π i :=
  (S.row (i+1)).g_desc ..

lemma rotate (i) : IsSES (S.edge i) (peel S i) :=
  IsSES.nine_right (S.ses i) (S.row (i+1)) (.zero_id _) (.id_zero _) (S.row i)
    (by rw [Tail.weak_inc, Category.id_comp]) (S.proj_edge i)
    (by rw [← S.weak_inc (show i ≤ i+1 by omega), Category.assoc,
      (S.row i).zero, comp_zero, zero_comp])
    (by rw [π_peel, Category.comp_id])

variable {S} {T : Tail Y} {f : X ⟶ Y} (m : S.Map T f)

lemma peeled (i) :
    peel S i ≫ m.rem i = m.rem (i+1) ≫ peel T i := by
  rw [← cancel_epi (S.π (i+1)), π_peel_assoc, m.π_rem, m.π_rem_assoc, π_peel]

variable {Z W : C} {U : Tail Z} {V : Tail W}
    {g : Y ⟶ W} {h : X ⟶ Z} {k : Z ⟶ W} (n : T.Map V g)

def chain : S.Map V (f ≫ g) where
  level i := m.level i ≫ n.level i
  level_inc _ := by rw [Category.assoc, n.level_inc, m.level_inc_assoc]

lemma gr_chain (i) : (chain m n).gr i = m.gr i ≫ n.gr i := by
  rw [← cancel_epi (S.proj i), Tail.Map.proj_gr, Tail.Map.proj_gr_assoc, Tail.Map.proj_gr,
    ← Category.assoc]; rfl

variable (r : S.Map U h) (s : U.Map V k) (e : f ≫ g = h ≫ k)

include e

lemma box_rem (i) : m.rem i ≫ n.rem i = r.rem i ≫ s.rem i := by
  rw [← cancel_epi (S.π i), m.π_rem_assoc, n.π_rem, r.π_rem_assoc, s.π_rem,
    ← Category.assoc, e, Category.assoc]

lemma box_gr (i) : m.gr i ≫ n.gr i = r.gr i ≫ s.gr i := by
  have := (rotate V i).mono
  rw [← cancel_mono (V.edge i), Category.assoc, ← n.edge_rem, ← m.edge_rem_assoc,
    Category.assoc, ← s.edge_rem, ← r.edge_rem_assoc, box_rem m n r s e]

end

section

variable {A B : CochainComplex C ℤ} (f : A ⟶ B) (R : Tail B) (d : ℤ)

abbrev root := mappingFiber (f ≫ R.π d)

/-- Test vanishing on a cutoff via the obstruction source. -/
lemma test (q : QuasiIso f) {P : StdD C} (x : locD.obj B ⟶ P)
    (h : locD.map (π (f ≫ R.π d)) ≫ locD.map f ≫ x = 0) :
    locD.map (R.inc d) ≫ x = 0 := by
  let t := mappingFiber.map (f ≫ R.π d) (R.π d) f (𝟙 _) (by simp)
  have : QuasiIso t := quasiIso_map ..
  have hz : locD.map (π (R.π d)) ≫ x = 0 := by
    rw [← cancel_epi (locD.map t), comp_zero, ← locD.map_comp_assoc,
      map_π, locD.map_comp_assoc, h]
  rw [← kernelMap_π _ _ (R.row d).zero, locD.map_comp_assoc, hz, comp_zero]

structure Latch (v : ℤ) where
  X : CochainComplex C ℤ
  Y : CochainComplex C ℤ
  g : X ⟶ Y
  S : Tail X
  T : Tail Y
  m : S.Map T g
  x : A ⟶ X
  y : B ⟶ Y
  cm : x ≫ g = f ≫ y
  cuts {i} : i ≤ v+1 → R.inc d ≫ y ≫ T.π i = 0

end

private lemma eq_map {X Y X' Y' : CochainComplex C ℤ}
    {g : X ⟶ Y} {g' : X' ⟶ Y'}
    {a a' : X ⟶ X'} {b b' : Y ⟶ Y'} {h : a ≫ g' = g ≫ b} {h' : a' ≫ g' = g ≫ b'}
    (ha : a = a') (hb : b = b') :
    mappingFiber.map g g' a b h = mappingFiber.map g g' a' b' h' := by subst_vars; rfl

namespace Latch

variable {A B : CochainComplex C ℤ} {f : A ⟶ B} {R : Tail B} {d v w : ℤ}
    (L : Latch f R d v)

abbrev layer (i) := mappingFiber (L.m.gr i)
abbrev rem (i) := mappingFiber (L.m.rem i)

abbrev hem (i) : L.layer i ⟶ L.rem (i+1) :=
  mappingFiber.map _ _ (L.S.edge i) (L.T.edge i) (L.m.edge_rem _)
abbrev rim (i) : L.rem (i+1) ⟶ L.rem i :=
  mappingFiber.map _ _ (peel L.S i) (peel L.T i) (peeled ..)

lemma ses (i) : IsSES (L.hem i) (L.rim i) :=
  mappingFiber.isSES_map (rotate L.S i) (rotate L.T i)

def skim {i} (h : i ≤ v+1) : R.R d ⟶ L.T.R i :=
  (R.row d).desc (L.y ≫ L.T.π i) (L.cuts h)

@[reassoc] lemma π_skim {i} (h : i ≤ v+1) :
    R.π d ≫ L.skim h = L.y ≫ L.T.π i :=
  (R.row d).g_desc ..

def skate {i} (h : i ≤ v+1) : root f R d ⟶ L.rem i :=
  mappingFiber.map _ _ (L.x ≫ L.S.π i) (L.skim h) (by
    rw [Category.assoc, L.m.π_rem, Category.assoc, π_skim,
      ← Category.assoc, L.cm, Category.assoc])

abbrev reached := show v ≤ v+1 by omega

lemma skate_rim :
    L.skate le_rfl ≫ L.rim v = L.skate reached := by
  rw [skate, rim, ← map_comp]
  apply eq_map
  · rw [Category.assoc, π_peel]
  · rw [← cancel_epi (R.π d), π_skim_assoc, π_peel, π_skim]

def Clear : Prop :=
  locD.map (L.skate reached) = 0

lemma last (x : IsIso (L.S.inc v)) (y : IsIso (L.T.inc v)) :
    L.Clear := by
  have a := (L.S.row v).isIso_f_iff.mp x
  have b := (L.T.row v).isIso_f_iff.mp y
  have := mappingFiber.π_isIso_of_isZero (L.m.rem v) b
  have z : IsZero (L.rem v) :=
    a.of_iso (asIso (π (L.m.rem v)))
  exact (locD.map_isZero z).eq_of_tgt ..

lemma first (x : IsZero (L.S.F v)) (h : L.Clear) :
    locD.map (π (f ≫ R.π d)) ≫ locD.map L.x = 0 := by
  have := (L.S.row v).isIso_g_iff.mpr x
  rw [← cancel_mono (locD.map (L.S.π v)), Category.assoc, ← locD.map_comp,
    ← locD.map_comp]
  have e : L.skate reached ≫ π _ = _ := map_π ..
  rw [← e, locD.map_comp, show _ from h, zero_comp, zero_comp]

variable (M : Latch f R d w)

/-- A comparison of stages. -/
structure Clutch where
  x : L.X ⟶ M.X
  y : L.Y ⟶ M.Y
  cm : x ≫ M.g = L.g ≫ y
  s : L.S.Map M.S x
  t : L.T.Map M.T y
  xx : L.x ≫ x = M.x
  yy : L.y ≫ y = M.y

namespace Clutch
variable {L M} (p : L.Clutch M)

abbrev layer (i) : L.layer i ⟶ M.layer i :=
  mappingFiber.map _ _ (p.s.gr i) (p.t.gr i) (box_gr _ _ _ _ p.cm _)

abbrev rem (i) : L.rem i ⟶ M.rem i :=
  mappingFiber.map _ _ (p.s.rem i) (p.t.rem i) (box_rem _ _ _ _ p.cm _)

lemma hem (i) :
    L.hem i ≫ p.rem (i+1) = p.layer i ≫ M.hem i := by
  unfold Latch.hem rem layer
  rw [← map_comp, ← map_comp]
  exact eq_map (p.s.edge_rem _) (p.t.edge_rem _)

lemma skate {i} (h : i ≤ v+1) (k : i ≤ w+1) :
    L.skate h ≫ p.rem i = M.skate k := by
  rw [Latch.skate, rem, ← map_comp]
  apply eq_map
  · rw [Category.assoc, p.s.π_rem, ← Category.assoc, p.xx]
  · rw [← cancel_epi (R.π d), π_skim_assoc, p.t.π_rem,
      ← Category.assoc, p.yy, π_skim]

lemma climb (adj : v+1 = w) (pad : locD.map (p.layer v) = 0)
    (h : L.Clear) : M.Clear := by
  subst w
  obtain ⟨a,e⟩ := StdD.sesLift (L.ses v) (locD.map (L.skate le_rfl)) (by
    rw [← locD.map_comp, L.skate_rim]
    exact h)
  rw [Clear, ← p.skate le_rfl, locD.map_comp, e, Category.assoc, ← locD.map_comp,
    p.hem, locD.map_comp, pad, zero_comp, comp_zero]

/-- It suffices for the layer to be hit quasi-isomorphically by a
kernel, with kernel transition zero in derived. -/
lemma layer_zero (i)
    {Q Q' : CochainComplex C ℤ}
    (q : Q ⟶ Q')
    (u : Q ⟶ L.S.G i) (hu : u ≫ L.m.gr i = 0)
    (u' : Q' ⟶ M.S.G i) (hu' : u' ≫ M.m.gr i = 0)
    (cm : q ≫ u' = u ≫ p.s.gr i)
    (qi : QuasiIso (kernelMap u _ hu))
    (z : locD.map q = 0) :
    locD.map (p.layer i) = 0 := by
  have e : q ≫ kernelMap u' _ hu' = kernelMap u _ hu ≫ p.layer i :=
    kernelMap_natural _ _ _ _ _ _ _ _ _ cm _
  rw [← cancel_epi (locD.map (kernelMap u _ hu)), ← locD.map_comp,
    ← e, locD.map_comp, z, zero_comp, comp_zero]

end Clutch
end Latch

variable {Q X Y Z : CochainComplex C ℤ}
    {S : Tail X} {T : Tail Y} {f : X ⟶ Y}

lemma gr_qi (m : S.Map T f) (h : ∀ i, QuasiIso (m.level i)) (i) :
    QuasiIso (m.gr i) :=
  LES.Ladder.quasiIso₃ ((S.ses i).ladder (T.ses i) _ _ _
    (m.weak _).symm (m.proj_gr _).symm) (h i) (h _)

lemma kqi (u : Q ⟶ X) (v : X ⟶ Y) (w : Y ⟶ Z) (g : X ⟶ Z)
    (z : u ≫ g = 0) (e : IsSES u v) (h : QuasiIso w) (cm : g = v ≫ w) :
    QuasiIso (kernelMap u g z) := by
  have := quasiIso_kernelMap _ _ e
  rw [← Category.id_comp (kernelMap u g z), kernelMap_natural u v e.zero u g z
    (𝟙 _) (𝟙 _) w (by simp) (by rw [Category.id_comp, cm])]
  infer_instance

end BSD.P4.Snake.Pulley

/-!
# DownCut from evaluation stairs

Final arrow: last-bill span tip → original paired complex (after
augmentation). At stage j consider the analogous arrow to the
positive-prefix restriction. Use uniform negative tape filtration
to get a latch of height m+1−j, layers identified via augmentation
with scalar layers, so we can climb at each stride.
-/

namespace BSD.P4.Snake

variable {ι T C : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
  [Category* C] [Abelian C]
  {S : Scene ι T} {V : Bundle S (CochainComplex C ℤ)}

variable [LinearOrder ι] {I J : Finset ι} {g : S.Tri J} {a : ℕ → ι → Cut T}


def PGrid.Aurora (G : PGrid S (CochainComplex C ℤ) I J) : Prop :=
  ∀ {K} (s : K ⊆ I) {L} (t : L ⊆ J),
    QuasiIso ((((G.sub s).swap.sub t).swap.exchange).hom.app 0)

open Pulley

namespace Eval

variable {G : PGrid S (CochainComplex C ℤ) I J}
    {W : NegSys S (CochainComplex C ℤ) J}
    (E : Eval G W)

abbrev ray := E.back.hom.app 0 ≫ G.song

abbrev rayTape (m) := chain (E.short.weave m) (G.songWash m)

lemma ray_cut {K} (s : K ⊆ I)
    {W' : NegSys S (CochainComplex C ℤ) J} {E' : Eval (G.sub s) W'}
    (l : Link [] E E') (h : l.base = G.res s) :
    (l.pair.map .nil).hom.app 0 ≫ E'.ray = E.ray ≫ G.night s := by
  have e : (l.pair.map .nil).hom ≫ E'.back.hom = E.back.hom ≫ (l.base.map .nil).hom :=
    l.back .nil
  rw [ray, ray, ← Category.assoc, ← NatTrans.comp_app, e, h, NatTrans.comp_app,
    Category.assoc, Category.assoc, G.song_night s]

abbrev dawnLine (m i) := (E.gr.weave m).gr i

variable {m i : ℤ}

lemma dawnLine_zero (q : Dot J m i) :
    E.dawnLine m i ≫ (E.rayTape m).gr i = 0 := by
  rw [rayTape, gr_chain, ← Category.assoc, (E.ses.thread q).zero, zero_comp]

lemma dawnLine_qi (q : Dot J m i)
    (h : QuasiIso ((G.songWash m).gr i)) :
    QuasiIso (kernelMap _ _ (E.dawnLine_zero q)) :=
  kqi _ _ _ _ _ (E.ses.thread q) h (gr_chain ..)

end Eval

namespace Eval.Stairs
variable {G : PGrid S (CochainComplex C ℤ) I J}
    {E : Eval G (NegSys.const V g)} (r : E.Stairs a)


variable (m p : ℤ) {j : ℕ}

abbrev latch (hj : j ≤ J.card) :
    Latch r.peak.ray (G.swap.eddy m p) (m+p+1) (m+1-j) where
  X := (r.step hj).pair.tuple.obj.obj 0
  Y := (G.sub (prefn_subset I j)).swap.base.Daybreak
  g := (r.step hj).ray
  S := (r.step hj).pair.tape0 m
  T := (G.sub (prefn_subset I j)).swap.wash m
  m := (r.step hj).rayTape m
  x := ((r.rise hj).pair.map .nil).hom.app 0
  y := G.night (prefn_subset I j)
  cm := r.peak.ray_cut _ (r.rise hj) rfl
  cuts h := G.eddy_night_zero _ _ _ _ (by rw [card_prefn]; omega)

abbrev clutch (hj : j < J.card) : (r.latch m p hj).Clutch (r.latch m p hj.le) where
  x := ((r.stride hj).pair.map .nil).hom.app 0
  y := (G.sub (prefn_subset I (j+1))).night (prefn_mono _ (by omega))
  cm := (r.step hj).ray_cut _ (r.stride hj) rfl
  s := (r.stride hj).pair.weave m
  t := (G.sub (prefn_subset I (j+1))).fade m _
  xx := by
    change _ ≫ _ = ((r.rise hj.le).pair.map .nil).hom.app 0
    rw [← r.pair_comp hj, NegSys.Hom.map_comp, On.comp_hom]
    rfl
  yy := G.night_night _ _

lemma stride_gr (hj : j < J.card) {i} (q : Dot J m i) (hq : idx J q.i = j) :
    locD.map (((r.stride hj).scalar.weave m).gr i) = 0 := by
  rw [← cancel_mono (locD.map ((r.step hj.le).scalar.spindle0 q).hom),
    ← locD.map_comp, NegSys.Hom.gr_spindle0, locD.map_comp,
    r.stride_pad hj q.mem hq, comp_zero, zero_comp]

variable (aur : G.Aurora)
include aur

lemma layer (hj : j < J.card) :
    locD.map ((r.clutch m p hj).layer (m+1-j.succ)) = 0 := by
  obtain ⟨x,hx,e⟩ := idx_surj J hj
  let q : Dot J m (m+1-j.succ) := ⟨x,hx,by omega⟩
  refine Latch.Clutch.layer_zero _ _ _ _ ((r.step hj).dawnLine_zero q)
    _ ((r.step hj.le).dawnLine_zero q) ?_ ?_ (r.stride_gr m hj q e)
  · exact box_gr _ _ _ _ (NatTrans.congr_app (r.stride hj).tuple_gr.symm 0) _
  · exact (r.step hj).dawnLine_qi q (gr_qi _
      ((G.sub (prefn_subset I (j+1))).level_qi m (fun _ t => aur _ t)) _)

lemma clear (hj : j ≤ J.card) : (r.latch m p hj).Clear := by
  induction hj using Nat.decreasingInduction with
  | self =>
    exact Latch.last _ (NegSys.tape_low _ (by simp) le_rfl) (NGrid.wash_low _ _ le_rfl)
  | of_succ j hj ih =>
    exact (r.clutch m p hj).climb (by omega) (r.layer m p aur hj) ih

lemma killed :
    locD.map (π (r.peak.ray ≫ (G.swap.eddy m p).π (m+p+1))) ≫ locD.map r.peakF = 0 := by
  have h : 0 ≤ J.card := Nat.zero_le _
  have key := (r.latch m p h).first (NegSys.tape_high _ (by simp) (by omega)) (r.clear m p aur h)
  rw [← r.riseF h, locD.map_comp, ← Category.assoc]
  exact (congrArg (· ≫ _) key).trans zero_comp

include r

/-- Cancellation of the obstruction on the diagonal level d+1. This is
`Maneuver.DownCut` for the evaluation span, after augmentation into
the paired positive total with diagonal filtration. -/
theorem down (x : locD.obj G.swap.base.Daybreak ⟶ locD.obj (V.obj.obj 0))
    (h : locD.map (E.back.hom.app 0) ≫ locD.map G.song ≫ x =
      locD.map (E.fwd.hom.app 0)) :
    locD.map ((G.swap.eddy m p).inc (m+p+1)) ≫ x = 0 := by
  have : QuasiIso G.song :=
    G.song_qi (aur (Finset.Subset.refl _) (Finset.Subset.refl _))
  have := r.peak_back
  refine test r.peak.ray _ _ ?_ x ?_
  · exact inferInstanceAs (QuasiIso (r.peak.back.hom.app 0 ≫ G.song))
  · have hp : locD.map r.peak.ray ≫ x = locD.map r.peakF := by
      erw [Eval.ray, locD.map_comp_assoc]
      exact r.sync _ h
    rw [hp]
    exact r.killed m p aur

end Eval.Stairs

end BSD.P4.Snake

end OAI.NumberTheory.BirchSwinnertonDyer
