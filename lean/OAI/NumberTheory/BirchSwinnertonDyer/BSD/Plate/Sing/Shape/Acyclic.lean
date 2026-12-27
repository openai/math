module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Chain

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing

/-!
An acyclic models lemma: two natural chain maps from chains to chains on
the square, agreeing in degree 0, are naturally homotopic. We solve on
universal cubes using the radial contraction. Because contraction on
a cube commutes with deleting a coordinate, we get a solution compatible
with degeneracies.
-/

open scoped unitInterval
namespace Shape

variable {X Y Z : Type} {n : ℕ}
variable {S : Shape X} {T : Shape Y} {U : Shape Z}
variable {f : X → Y} {g : Y → Z}

def universal (n : ℕ) : (model n).Cube n := ⟨id, Blends.id⟩

theorem Map.diag : S.Map (S.prod S) (fun x => (x,x)) :=
  Map.id.prodMk .id

theorem Map.square (hf : S.Map T f) :
    (S.prod S).Map (T.prod T) (Prod.map f f) :=
  hf.prodMap hf

namespace Acyclic

abbrev Sq (S : Shape X) := S.prod S

def scale (x : Box n) (t : I) : Box n :=
  fun i => Set.Icc.convexComb 0 (x i) t

def radial (x : Box n × Box n) (t : I) : Box n × Box n :=
  (scale x.1 t, scale x.2 t)

theorem radial_map : (Sq (model n)).Map (Sq (model n)).path radial := by
  intro m c hc
  constructor
  · exact fun i => Blend.comb (.const 0) ((hc.1 i).comp .tail) (.proj 0)
  · exact fun i => Blend.comb (.const 0) ((hc.2 i).comp .tail) (.proj 0)

def cone : (Sq (model n)).ch →+ (Sq (model n)).ch :=
  P.comp (mapCh radial_map).toAddMonoidHom

theorem cone_deg : DG.OfDeg (Sq (model n)).ch (Sq (model n)).ch (-1) cone :=
  fun _ _ hx => deg_P ((mapCh radial_map).deg₀ hx)

theorem radial_zero (x : Box n × Box n) : radial x 0 = 0 := by
  apply Prod.ext <;> funext <;> simp [radial, scale]

theorem radial_one (x : Box n × Box n) : radial x 1 = x := by
  apply Prod.ext <;> funext <;> simp [radial, scale]

theorem cone_fills {x : (Sq (model (n+1))).ch}
    (hx : (Sq (model (n+1))).ch.Deg (-(n+1 : ℕ)) x)
    (h : (Sq (model (n+1))).ch.d x = 0) :
    (Sq (model (n+1))).ch.d (cone x) = x := by
  simp only [cone, AddMonoidHom.comp_apply, DG.Hom.coe_toAddMonoidHom, d_P,
    DG.Hom.d_apply₀, h, map_zero, sub_zero, mapCh_mapCh]
  rw [mapCh_congr ((Map.eval 1).comp radial_map) .id radial_one, mapCh_id, DG.id_apply, sub_eq_self]
  clear h
  induction x,hx using chain_ind_dim with
  | gen c =>
    rw [mapCh_gen]
    refine Cube.gen_zero _ ⟨0, fun _ _ _ => ?_⟩
    simp [radial_zero]
  | _ => simp [*]

theorem del (i : Fin (n+1)) : (model (n+1)).Map (model n) (Box.del i) :=
  fun _ _ => (Blends.del i).comp

theorem del_cone (i : Fin (n+1)) (x) :
    mapCh (del i).square (cone x) = cone (mapCh (del i).square x) := by
  simp only [cone, AddMonoidHom.comp_apply, DG.Hom.coe_toAddMonoidHom, mapCh_P, mapCh_mapCh]

structure Op (i : ℤ) where
  app : ∀ {X} {S : Shape X}, S.ch →+ (Sq S).ch
  degree : ∀ {X} {S : Shape X}, DG.OfDeg S.ch (Sq S).ch i app
  natural : ∀ {X Y} {S : Shape X} {T : Shape Y} {f} (hf : S.Map T f) (x),
    app (mapCh hf x) = mapCh hf.square (app x)

instance {i} : Zero (Op i) :=
  ⟨⟨0, fun _ => DG.deg_zero .., by simp⟩⟩

/-- Attempt a filling on a cube by the universal model. -/
def attempt (F : Op 0) (c : S.Cube n) : (Sq S).ch :=
  mapCh c.isMap.square (cone (F.app (universal n).gen))

theorem attempt_zero (F : Op 0) (c : S.Cube n) (hc : Degen c) : attempt F c = 0 := by
  obtain ⟨i,h⟩ := hc
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    unfold attempt
    rw [← Cube.del_face h 0]
    change mapCh ((c.face i 0).isMap.square.comp (del i).square) _ = 0
    rw [← mapCh_mapCh (c.face i 0).isMap.square (del i).square,
      del_cone, ← F.natural (del i), mapCh_gen,
      Cube.gen_zero _ ⟨i, skips_del i⟩]
    simp

def attemptLift (F : Op 0) : S.ch →+ (Sq S).ch :=
  chainLift fun _ => attempt F

theorem attemptLift_gen (F : Op 0) (c : S.Cube n) :
    attemptLift F c.gen = attempt F c :=
  chainLift_gen _ _ (attempt_zero F c)

def lift (F : Op 0) : Op (-1) where
  app := attemptLift F
  degree {X S} := by
    intro j x hx
    induction x,hx using chain_ind_deg with
    | zero => simp
    | neg => simp [*]
    | add _ _ _ _ a b => simpa using a.add b
    | gen n c e =>
      subst j
      rw [attemptLift_gen, attempt]
      exact (mapCh _).deg₀ (cone_deg ((DG.ofDeg_zero.mp F.degree) (universal n).deg_gen))
  natural hf x := by
    induction x using chain_ind with
    | gen =>
      rw [mapCh_gen, attemptLift_gen, attemptLift_gen]
      unfold attempt
      rw [mapCh_mapCh]
    | _ => simp [*]

/-- Filling succeeds if the universal input has closed image. -/
theorem lift_eq (F : Op 0)
    (h : (Sq (model (n+1))).ch.Cycle (F.app (universal (n+1)).gen))
    {x : S.ch} (hx : S.ch.Deg (-(n+1 : ℕ)) x) :
    (Sq S).ch.d ((lift F).app x) = F.app x := by
  induction x,hx using chain_ind_dim with
  | gen c =>
    change (Sq S).ch.d (attemptLift F c.gen) = _
    rw [attemptLift_gen, attempt, DG.Hom.d_apply₀,
      cone_fills (DG.ofDeg_zero.mp F.degree (universal _).deg_gen) h,
      ← F.natural c.isMap, mapCh_gen]
    rfl
  | _ => simp [*]

structure Input where
  f : ∀ {X} {S : Shape X}, S.ch.Hom (Sq S).ch
  natural : ∀ {X Y} {S : Shape X} {T : Shape Y} {g} (hg : S.Map T g) (x),
    f (mapCh hg x) = mapCh hg.square (f x)
  kills : ∀ {X} {S : Shape X} (c : S.Cube 0), f c.gen = 0

namespace Input

variable (A : Input)

def gap (K : Op (-1)) : Op 0 where
  app {X S} := A.f.toAddMonoidHom - K.app.comp S.ch.d
  degree {X S} := by
    intro j x hx
    exact (A.f.deg hx).sub ((K.degree hx.d).cast (by omega))
  natural hf x := by simp [A.natural, K.natural]

def seq : ℕ → Op (-1)
  | 0 => 0
  | n+1 => lift (A.gap (seq n))

theorem seq_eq {x : S.ch} (hx : S.ch.Deg (-n) x) :
    (Sq S).ch.d ((A.seq n).app x) = A.f x - (A.seq (n-1)).app (S.ch.d x) := by
  induction n generalizing X with
  | zero =>
    change (Sq S).ch.d 0 = A.f x - 0
    rw [map_zero, sub_zero]
    induction x,hx using chain_ind_dim with
    | gen => simp [A.kills]
    | zero => simp
    | neg _ _ ih => simp [← ih]
    | add _ _ _ _ ih jh => simp [← ih, ← jh]
  | succ n ih =>
    rw [seq]
    apply lift_eq (A.gap (A.seq n)) _ hx
    let c := universal (n+1)
    change DG.d _ (A.f c.gen - _) = 0
    rw [map_sub, DG.Hom.d_apply₀, AddMonoidHom.comp_apply,
      ih (c.deg_gen.d.cast (show _ = -(n:ℤ) by omega))]
    simp

/-- Natural nullhomotopy. -/
def K : S.ch →+ (Sq S).ch :=
  chainLift fun n c => (A.seq n).app c.gen

theorem K_gen (c : S.Cube n) :
    A.K c.gen = (A.seq n).app c.gen :=
  chainLift_gen _ _ fun h => by rw [c.gen_zero h, map_zero]

theorem K_of_deg {x : S.ch} (hx : S.ch.Deg (-n) x) :
    A.K x = (A.seq n).app x := by
  induction x,hx using chain_ind_dim <;> simp [K_gen, *]

theorem homotopy (x : S.ch) :
    (Sq S).ch.d (A.K x) = A.f x - A.K (S.ch.d x) := by
  induction x using chain_ind with
  | gen n c =>
    rw [K_gen, A.seq_eq c.deg_gen]
    cases n with
    | zero => simp
    | succ n => rw [A.K_of_deg (n := n) (c.deg_gen.d.cast (by omega))]; rfl
  | _ => simp [*] <;> abel

theorem K_natural (hf : S.Map T f) (x) :
    A.K (mapCh hf x) = mapCh hf.square (A.K x) := by
  induction x using chain_ind with
  | gen n c =>
    rw [A.K_of_deg ((mapCh hf).deg₀ c.deg_gen), A.K_gen, (A.seq n).natural]
  | _ => simp [*]

theorem K_degree : DG.OfDeg S.ch (Sq S).ch (-1) A.K := by
  intro j x hx
  induction x,hx using chain_ind_deg with
  | zero => simp
  | neg => simp [*]
  | add _ _ _ _ a b => simpa using a.add b
  | gen n c e =>
    rw [K_gen]
    exact (A.seq n).degree (c.deg_gen.cast e)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Shape.Acyclic.Input
