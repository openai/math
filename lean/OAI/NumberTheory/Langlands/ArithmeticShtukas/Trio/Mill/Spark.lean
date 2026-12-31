module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Trio.Mill.Running
import OAI.NumberTheory.Langlands.GraphSquare
import OAI.NumberTheory.Langlands.Wires.Lattice

/-!
# Patch discrepancy estimate
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Trio.Mill
open scoped Ac _root_.Topology
open ArithmeticIntersections FundamentalCurve Filter

lemma spill {A B : Ac.{0}} [Abel B] {X Y : A} {F G : AF A B} (r : AT F G)
    (f : Mor (F X) (F Y)) {p : Sb (G (bip X Y))}
    (h : (r.app _).push (F.graphSb f) ≤ p)
    (u : Mor (G X) (G Y)) :
    (f ≫ₐ r.app Y - r.app X ≫ₐ u).range ≤
      (G.map bip.snd - G.map bip.fst ≫ₐ u).push p := by
  intro z hz
  obtain ⟨x,rfl⟩ := Mor.mem_range.mp hz
  refine Mor.mem_push.mpr ⟨(r.app _ (F.pair x (f x))),
    h (Mor.mem_push.mpr ⟨_,F.pair_mem_graphSb.mpr rfl,rfl⟩), ?_⟩
  rw [Mor.sub_apply,Mor.seq_apply,r.map_on_app,r.map_on_app,F.fst_pair,F.snd_pair,
    Mor.sub_apply,Mor.seq_apply,Mor.seq_apply]

variable [GenericKit.{0}] [Wires.ExtensionKit.{0,0}] {c : Trio} (m : c.Mill) {X Y Z : c.B.R.N}
variable [Serre.Available.{0}] [Brew] [HavePrior]

abbrev Sound (X Y) := Mor (m.stageX X) (m.stageX Y)
abbrev fromNoise (v : m.I → Mor (c.G X) (c.G Y)) : m.Sound X Y :=
  m.knit _ _ v

def nail (Q : m.Row) (u : m.Sound X Y) :
    Mor (m.stage Q (bip X Y)) (m.stage Q Y) :=
  (m.stage Q).map bip.snd - ((m.stage Q).map bip.fst ≫ₐ Q.T ◁ₐ u)

lemma nail_local (Q : m.Row) (v : m.I → Mor (c.G X) (c.G Y)) (i) :
    m.col i (m.nail Q (m.fromNoise v)) = Q.slot i ◁ₐ c.notch (v i) := by
  rw [notch]
  change _ = (tLeft _).map (_ - _)
  rw [AF.map_sub,AF.map_seq]
  rfl

variable {x : c.S.pred (bip X Y)} {f : c.Loop (c.G X) (c.G Y)}

lemma splash (hx : c.Tracks x f) (w) {a} (ha : 0 < a)
    {Q : m.Row} (u : m.Sound X Y) (r : m.Thread (m.whole a) Q)
    (hr : r.flow) {t} (ht : 0 < t) :
    m.E.W.crk t
        (m.line w a x ≫ₐ m.right (r.mat w) (m.stageX Y) -
          m.right (r.mat w) (m.stageX X) ≫ₐ m.left Q.T (m.lift.map u)) ≤
      rk (m.post (m.nail Q u) (Q.view w ht x)) := by
  apply (len _).sb_mono
  rw [Wires.coeff_sub,Wires.coeff_seq,Wires.coeff_seq,left,m.E.R.active.wl_passive]
  change (m.k _ _ ≫ₐ m.k _ _ - m.k _ _ ≫ₐ (m.ev t).map (Q.T ◁ₐ u)).range ≤ _
  rw [ride_k,ride_k,post,nail,AF.map_sub,AF.map_seq]
  refine spill (ride (r.tick w) t) (p := Q.view w ht x) _ ?_ _
  rw [m.casts hx w ha t ht]
  exact run_flow r hr w ht x

variable [WindowCore]

lemma spark (hx : c.Tracks x f) {n} (hn : (c.rung n).mem x) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ z : m.I → c.Pt, ∀ g ∈ c.D.patch n, ∀ t : ℝ, 0 < t →
      m.E.W.crk t (
        m.line (.point z) a x ≫ₐ m.right ((m.proj a n g).mat (.point z)) (m.stageX Y) -
        m.right ((m.proj a n g).mat (.point z)) (m.stageX X) ≫ₐ
          m.left _ (Slots.pointwise (D := c.D) (B := c.A) m.U
            (fun i => c.D.rot g (z i)) (fun y => c.A.W.wire.map (f y)))) ≤ ε * t * a := by
  filter_upwards [self_mem_nhdsWithin, (eventually_all_finset (c.D.patch n)).mpr
    (fun g _ => hx.glint hn m.focus g ε he)] with a ha h z g hg t ht
  let u := m.fromNoise (fun i => f (c.D.rot g (z i)))
  have pt : Slots.pointwise (D := c.D) (B := c.A) m.U
      (fun i => c.D.rot g (z i)) (fun y => c.A.W.wire.map (f y)) = m.lift.map u :=
    m.U.bmat_wire _ _ _ u
  rw [pt]
  refine (m.splash hx _ ha u _ ((m.whole a).snip_flow _ (m.shrink a n g)) ht).trans ?_
  apply le_of_tendsto (m.post_len _ _)
  filter_upwards [h g hg] with i hi
  dsimp only [u]
  rw [m.nail_local]
  exact hi _ (m.rank i) (z i) ht

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Trio.Mill
