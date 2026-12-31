module
public import OAI.NumberTheory.Langlands.BlochKato.Price.Bay.Drift
public import OAI.NumberTheory.Langlands.BlochKato.Price.Stabilization.Stable
public import OAI.NumberTheory.Langlands.BlochKato.Price.Flip
public import OAI.NumberTheory.Langlands.BlochKato.Price.PairMap
public import OAI.NumberTheory.Langlands.BlochKato.Price.Laws
public import OAI.NumberTheory.Langlands.BlochKato.Price.PairRank
public import OAI.NumberTheory.Langlands.BlochKato.Price.Ground
import OAI.NumberTheory.Langlands.BlochKato.Price.Wire

/-!
# Lines as pair maps
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.BlochKato.Price.Bay

open scoped Ac

section

variable {O : Type} [CommRing O] {A : Site O}
variable {D : Deck A} {M : Dock D}


def deck (u : A.Frame) : Deck A where
  C := A.venue u
  val := {
    toFun := stamp
    map_zero' := rfl
    map_add' := stamp_add
  }
  inj h := stamp_inj h
  seq := stamp_seq
  full h k := ⟨⟨_,h,k⟩, rfl⟩
  obj := spot_obj
  all h := ⟨⟨_,h⟩, rfl⟩
  map := stamp_tMap
  unit := rfl
  val_L := stamp_tLUnit_hom
  val_Linv := stamp_tLUnit_inv
  val_Rho := stamp_tRUnit_hom
  val_Rinv := stamp_tRUnit_inv
  val_B := stamp_tBraid_hom
  val_A := stamp_tAssoc_hom
  val_Ainv := stamp_tAssoc_inv

def mirror (u : A.Frame) : Mirror A where
  u := u
  op := A.op u
  v := A.opFrame u
  back := (FlipSite.flip0 A).symm
  mul _ _ := rfl
  e := rfl
  obj _ := Iff.rfl
  t _ _ := rfl
  go g _ := by cases g <;> rfl

def weight (r : A.Rate) : Weight A := ⟨r.val,r.unit,r.mul,r.right,r.left⟩

lemma sound (r : A.Rate) : (weight r).Sound := ⟨r.zero,r.add_le⟩

variable {K : Type} [CommRing K] [Algebra O K]
variable {s : Set ℝ} {P : Pre O K s} {u : A.Frame}
variable {L : Line (mirror u) P} {i j : s}

namespace Line

def carryScript {C : Ac.{0}} [Tensor C] {B E : Site O} (s : Script C B)
    {f} (h : Strict B E f) : Script C E where
  map g := f (s.map g)
  obj x := h.obj (s.obj x)
  add x y := by rw [s.add,h.add]
  seq x y := by rw [s.seq,h.mul]
  unit := by rw [s.unit,h.e]
  t x y := by rw [s.t,h.t]
  L x := by rw [s.L,h.L]
  R x := by rw [s.R,h.Rho]
  B x y := by rw [s.B,h.braid]
  A x y z := by rw [s.A,h.assoc]

def leftScript (h : Strict _ _ (L.leave i)) : Script (A.venue u).ac.op (P.S i) :=
  carryScript (A.toOpScript u) h

def left (h : Strict _ _ (L.leave i)) : TFun (A.venue u).ac.op (P.venue i) :=
  (leftScript h).tfun _

def right (h : Strict _ _ (L.arrive j)) : TFun (A.venue u) (P.venue j) :=
  h.hom.tfun _ _

lemma left_linear (h : Strict _ _ (L.leave i)) :
    VLinear (C := (A.venue u).op) (left h) := by
  intro X Y a f
  exact stamp_inj (h.smul a ((mirror u).send (stamp f.unop)))

lemma right_linear (h : Strict _ _ (L.arrive j)) :
    VLinear (right h) := h.hom.linear _ _

namespace Pair

variable (p : L.Pair i j) {X Y : A.venue u}

include p

lemma fit (f : Mor X Y) :
    P.gate i j (L.leave i ((mirror u).send (spot X))) (L.arrive j (spot Y))
      (L.ticket i j (stamp f)) =
      L.ticket i j (stamp f) := by
  rw [Pre.gate_apply,p.get,spot_stamp,p.put,stamp_spot]

lemma zero : L.ticket i j 0 = 0 := by simpa using p.add 0 0

def routePair (d : i ≠ j) :
    PairMap P i j (left p.leave) (right p.arrive) where
  ne := d
  val := {
    toFun := fun f => L.ticket i j (stamp f)
    map_add' := fun f g => p.add (stamp f) (stamp g)
    map_zero' := p.zero
  }
  lives f := p.lives (stamp f)
  pre f g := (p.put (stamp g) (stamp f)).symm
  post f g := (p.get (stamp g) (stamp f)).symm
  tensor f g := by
    change L.ticket _ _ _ = P.gate _ _ _ _
      (P.t (L.ticket _ _ (stamp f)) (L.ticket _ _ (stamp g)))
    rw [← p.t]
    exact (p.fit (f ⊗ₐ g)).symm
  unit := by
    rw [← p.unit]
    exact (p.fit (aid (tUnit (A.venue u)))).symm

end Pair
end Line

end

namespace Drift

variable {k : Type} [NormedField k] [IsUltrametricDist k]
variable {A : Site (o k)} {s : Set ℝ} {b : ℝ}

lemma control (u : A.Frame) (r : A.Rate) (hs : Stops s) (hb : 0 < b) :
    WidthControl (mirror u) (weight r) b s where
  single C i := by rw [C.width_singleton i.property]; exact hb.le
  pair C L {i j} e pair prices := by
    let E := tUnit (A.venue u)
    have dim : (r.rank u).dim (bip E E) = 2 := by
      have one : (r.rank u).dim E = 1 := (r.rank u).unit
      rw [Rank.dim_bip,one]
      norm_num
    have eq : (2:ℝ) ^ (C.width {i.val,j.val}) =
        2 ^ (b * (j.val - i.val)) := calc
      _ = C.h (L.ticket i j (spot (bip E E))) := ((pair.routePair e.ne).bin C.charge).symm
      _ = ((r.rank u).dim (bip E E) : ℝ) ^ (b * (j.val - i.val)) := prices.exact (spot_obj _)
      _ = _ := by rw [dim]; norm_num
    rw [(Real.strictMono_rpow_of_base_gt_one (by norm_num : (1:ℝ)<2)).injective eq]
    exact mul_le_of_le_one_right hb.le
      (sub_le_self _ (hs.bounds i.property).1 |>.trans (hs.bounds j.property).2)

def expand {P : Pre (o k) (o k) s} {q : Charge P} (g : Ground P q b) :
    Post P g.room.toPre where
  incl := Set.Subset.rfl
  site i := (Strict.ident (P.S i)).hom
  map := g.lift
  add := map_add g.lift
  smul a x := g.lift.map_smulₛₗ a x
  unit := g.lift_u
  prod := g.lift_t
  act := g.lift_act
  outside {i} h := False.elim (h i.property)

lemma send (api : KioskAPI) [InflateAPI] [UltraAPI] (u : A.Frame) (r : A.Rate)
    (table : Table (weight r))
    (hb : 0 < b) (pay : ∀ a : o k, (r.val (a • A.e) : ℝ) = ‖(a : k)‖ ^ b⁻¹)
    (hs : Stops s) :
    Sends (mirror u) (weight r) b s := by
  apply spread hs (control u r hs hb)
  intro t ht fin
  obtain ⟨P,q,L,gl,pl⟩ := finite_line api (deck u) (mirror u) _ (sound r) table ht fin
  obtain ⟨g⟩ := q.ground hb (fun a x => by rw [← pay]; exact Line.scalar_of_paid ht gl pl a x)
  let f := expand g
  refine ⟨_, f.line L, ⟨?_,?_⟩, ?_⟩
  · intro i j e
    exact f.pair (gl.pair e)
  · intro i j l e e'
    exact f.trio (gl.trio e e')
  · intro i j e
    simpa only [one_mul] using f.prices hb.le g.h (pl e)
