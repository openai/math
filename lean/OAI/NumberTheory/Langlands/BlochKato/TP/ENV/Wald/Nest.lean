module

public import OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Wald.Upper
public import OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Wald.Fir
public import OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Warren
public import OAI.NumberTheory.Langlands.BlochKato.TP.ENV.CurlInk
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Gleam.Vicinal

/-!
# Construction of wing lifts

Vertex columns obtained by pull-up of representatives, then gluing of the
meromorphic scalar coordinates. The carriers allow moving representatives
to a common amount when using the lifts on an edge.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Wald

section

open DC

variable {R : Type} [Ring R] {X Y : DC R} {I J : Type} [Fintype I]

def onCyc (m : Matrix J I (X ⟶d Y)) :
    (I → X.cycles 0) →ₗ[R] (J → Y.cycles 0) where
  toFun u j := ⟨matVec m (fun i => (u i).val) j,
    (Y.cycles 0).sum_mem (fun i _ => ((m j i).cycles 0 (u i)).property)⟩
  map_add' u v := funext fun j => Subtype.ext (congrFun (matVec_add m
    (fun i => (u i).val) (fun i => (v i).val)) j)
  map_smul' r u := funext fun j => Subtype.ext (congrFun (matVec_smul m r
    (fun i => (u i).val)) j)

end

open Studio Local BKF CMP
open Shader
open scoped DC

variable {K R : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K] [Ring R]
  {S : Spools R (Paint K)} {B : Album S.nominal}
  {p : ℕ} [Fact p.Prime] {I : Type} [Fintype I] [DecidableEq I]
  {k : Kit p I}
  {g : Gleam p (S.warp p) (tack K)}
  {T : Staff (S.warp p) I} {O : Coat (ofKit k) T}
  {ρ : AbsGal ℚ →* Matrix I I ℤ_[p]} {D : Finset (Place ℚ)}
  {W : k.Wing}


variable {A : Affix S.F B}

variable (A O ρ D g W) in
structure Nest : Prop where
  seat : O.Seated ρ D g
  den : O.Warren ρ D g W
  sound : W.Sound.{0}
  res (v) : ρ ((base p).galMap v) = k.ρ v
  vic : g.Vicinal
  ill : A.Illustrated
  ops : B.Operates
  ink (m) : Gleaming (W.ink ρ) m (vee p)

namespace Nest

variable (w : Nest g O ρ D W A)
include w

lemma ticks (x a c m) : Ticks p x (O.due x a c m) :=
  ⟨_, O.cost_nonneg w.seat.pos.le .., rfl⟩

def mat (x r) : VertexPull O x r := (w.den.pull x r).choose

lemma mat_law (x r) : PullLaw W ρ g (w.mat x r) := (w.den.pull x r).choose_spec

/-- Pull-up of vertex representatives. -/
abbrev nest (x r m) := onCyc (w.mat x r m)

def loft : Upper B k where
  upper x r m := graft w.ill.toBilled p m sprout_bower (w.ticks x r r m).growth ∘ₗ
    LinearMap.pi (fun i => LinearMap.proj (.inl i) ∘ₗ w.nest x r m)

lemma holds (x r m) (u : sky S k x m) :
    Holds w.ill.toBilled p sprout_bower (w.ticks x r r m).growth
      (fun i => w.nest x r m u (.inl i)) (w.loft.upper x r m u) :=
  holds_graft _ _ w.ops.toBasic _ _ _

lemma down (x r) {m n} (i : m ≤ n) (u : sky S k x n) :
    w.loft.upper x r m (fun j => ((((S.warp p).cap _ _ _).down i).cycles 0) (u j)) =
      (B.map (digits.down p I i) (Fan.vertex x).test).loc (rat p).toPlace
        (w.loft.upper x r n u) := by
  have h := O.due_mono w.seat.pos.le x r r i
  refine ((w.holds x r n u).follows w.ops.toBasic (w.holds x r m _) i
    (w.ticks x r r n).growth le_rfl h ?_).symm
  intro j
  rw [Fabric.capUp_self]
  exact congrFun ((w.mat_law x r).down i h (fun j => (u j).val)) (.inl j)

variable {x y : ℕ} {L : Set (Paint K)} {d : Paint K}
variable {m : ℕ}

/-- Vertex representatives transferred to an edge, at a common amount. -/
lemma carry {X : Test} {h : Bower A X x L} {l : Growth x d} {q : X ≤ sprout y}
    (r) (post : Raven w.ill.toBilled p (digit p m) h l sprout_bower
      (w.ticks y r r m).growth q)
    (seen : ((S.warp p).F m).CapSeen (tick K p y) [tick K p x] L d)
    (z : ((S.warp p).F m).CapTo [tick K p y] ∅ 0 [tick K p x] L 0)
    (nd : 0 ≤ d) (v : sky S k y m) :
    ∃ u : k.Wide → (cedar S p m x L d).cycles 0,
      Holds w.ill.toBilled p h l (fun i => u (.inl i))
        ((B.plain _ q).loc _ (w.loft.upper y r m v)) ∧
      (ofKit W.over).Tech (pad k ρ) r r m ((g.lit m y).capAct seen)
        (across (((S.warp p).F m).capUp _ _ nd) (fun i => z.map.f (v i).val))
        (fun i => (u i).val) :=
  ⟨fun i => post.send.cycles 0 (w.nest y r m v i),
    (w.holds y r m v).raven w.ops.toBasic post,
    post.postage.tech seen z nd ((w.mat_law y r).tech m
      (w.ticks y r r m).nn (fun i => (v i).val))⟩

/-- Discrepancy representatives for a decoded edge input. -/
lemma spike (ws : Wells O w.ill.toBilled)
    {X : Fan} (h : Base X x L) (l : Growth x d)
    {a c f} (le : -drip K x f + O.due x a c m ≤ d) (i : -drip K x f ≤ d)
    (z : (feeder T x L a c f (tuner p) m).cycles 0) :
    ∃ u : I → (cedar S p m x L d).cycles 0,
      Holds w.ill.toBilled p h.bower l u
        (ws.river.ins X x L a c f (vee p) (tuner p) m z) ∧
      (ofKit k).Tech ρ a c m ((g.lit m x).capOne L d)
        (across (((S.warp p).F m).capUp _ _ i) (O.cab x a c m L _ z.val))
        (fun j => (u j).val) := by
  refine ⟨fun j => (O.glance x a c m [tick K p x] L le j).cycles 0 z,
    ?_, w.seat.toCushioned.tech_cab le i z.val⟩
  intro j
  have eq : (vein O x a c m L j).capMap [tick K p x] le =
      O.glance x a c m [tick K p x] L le j := by
    rw [vein,Fabric.Op.putL,Fabric.Op.capMap_pay]
    exact Fabric.Op.capMap_comp _ _ _ le (add_zero d).le
  have a := ws.leaf_vein h l a c m f j le z
  rw [eq] at a
  exact a

lemma glow_eq (gx gy) : glow (W.ink ρ) gx gy = curl W ρ gx gy :=
  (curl_lens w.sound w.res gx gy).symm

/-- The loft satisfies the wing equations. -/
lemma wingFin (ws : Wells O w.ill.toBilled) : WingFin O W g ρ ws.river w.loft := by
  refine ⟨fun x r => w.down x r, ?_⟩
  intro X x y E root leaves he qx qy ne l h b sash pos r s a c step f nn M hop
    m rx ry u v z eq t nom
  let V := g.venue x y E
  have bx : Base X x {seam x y E} :=
    ⟨root, by rw [Fan.edge_cut leaves,root,he]⟩
  have pair : V.PairGood := w.vic.pair ne sash.nonneg sash.compact
  -- Common amount.
  have fee := w.ticks x a c m
  let amount : Growth x (-drip K x f) := ⟨f,rfl⟩
  obtain ⟨d,grow,le,⟨vx⟩,⟨vy⟩⟩ := meeting w.ill.toBilled (digit p m) bx.bower
    (amount.add fee.growth) (add_nonneg nn fee.nn) qx qy
    (pair.lxReg m) (pair.lyReg m) (pair.xy m) (pair.yx m)
    (w.ticks x r r m) (w.ticks y s s m)
  have hi := (le_add_of_nonneg_right fee.nn).trans le
  have nd := nn.trans hi
  -- Representatives.
  obtain ⟨tx,hx,ux⟩ := w.carry r vx
    (((S.warp p).F m).capSeen_of_mem (List.mem_cons_self ..)) rx nd u
  obtain ⟨ty,hy,uy⟩ := w.carry s vy (pair.seenR m d) ry nd v
  obtain ⟨tv,hv,uv⟩ := w.spike ws bx grow le hi z
  have hw := holds_mark w.ill.toBilled p w.ops.toBasic bx.bower grow
    sprout_bower qy ry nd (fun i => v (.inr i)) t nom
  -- Reduce Laurent comparison to spot equation. Now use crossing.
  refine holds_eq w.ill w.ops _ (w.ink m) bx.bower grow leaves he qy rfl
    hv hx hy hw ((g.clock m).place x) ?_
  intro gx gy N Z pn pz i
  rw [w.glow_eq] at pz
  obtain ⟨F,U,mem,zero⟩ := (w.den.eqEth ne sash pos pair sash.nonneg step nn hop m
    (fun i => rx.map.f (u i).val) (fun i => ry.map.f (v i).val)
    (O.cab x a c m _ _ z.val) eq hi
    (fun i => (tx i).val) (fun i => (ty i).val) (fun i => (tv i).val)
    ux uy uv gx gy N Z pn pz).exists
  exact ⟨F,U,mem,V.piece_capTo sash.nonneg F _ m d,zero i⟩

end Nest

end OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Wald
