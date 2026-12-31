module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Reset
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Zoom
import OAI.NumberTheory.Langlands.LatticeModifications.Compression.StageBasic
import OAI.NumberTheory.Langlands.EN.CapAlg
import OAI.NumberTheory.Langlands.EntropyTensorBasic
import OAI.NumberTheory.Langlands.EN.GeoBasic

/-!
# Correctness of wiring certificates
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

open EN Lab LatticeModifications Compression

variable {ι : Type} [Fintype ι] [DecidableEq ι] {H : Geo finiteKit}
variable {M A : Lab finiteKit} {Λ : Period ι}

variable {Q : Lab finiteKit} {σ : V ι} {d : Dial ι H} {w : ℝ}

namespace Pasture

abbrev τ (P : Pasture σ) (a : Catalyst ι Unit) := a.q ∘ P.move
abbrev amp (P : Pasture σ) (d : Dial ι H) (a : Catalyst ι Unit) :=
  a.signal (P.dial d).J d.t d.x

variable {P : Pasture σ} {a : Catalyst ι Unit}

omit [DecidableEq ι] [Fintype ι] in
lemma Cover.add (h : P.Cover d a) {x y : GG ι} (hx : x ∈ P.field) (hy : y ∈ P.field) :
    P.τ a (x+y) = P.τ a x + P.τ a y := by
  unfold Cover at h
  simp only [τ, Function.comp_apply,map_add]
  exact h.add _ hx _ hy

omit [DecidableEq ι] [Fintype ι] in
lemma Cover.sub (h : P.Cover d a) {x y : GG ι} (hx : x ∈ P.field) (hy : y ∈ P.field) :
    P.τ a (x-y) = P.τ a x - P.τ a y := by
  rw [eq_sub_iff_add_eq,← h.add (sub_mem hx hy) hy,sub_add_cancel]

omit [DecidableEq ι] in
lemma Cover.cap (h : P.Cover d a) (g : d.Good w) : Caps a.C (P.amp d a) 0 d.t := by
  have := g.geo.control
  exact Catalyst.Covers.caps_signal h (P.dial_good g).valid g.caps

variable {x : State H A} {z : Watch Λ A} {e : ℝ}

lemma injected [Duets] (g : d.Good w) (eq : d.J.J = Λ.ml)
    (c : P.Cover d a) {q : Q → GG ι} (rep : Transversal Λ.ml P.field q)
    (l : Flush d z x e) :
    miss a.C (P.τ a ∘ radio z q) d.t (P.amp d a) (x ⊗ₑ anchor H Q d.t) ≤ e := by
  have := g.geo.control
  have sm u := rep.le (stamp_mem u)
  let f : Λ.rat →+ a.C := AddMonoidHom.mk' (P.τ a ∘ stamp Λ) fun u v => by
    rw [Function.comp_apply,map_add]
    exact c.add (sm u) (sm v)
  have code {A : Lab finiteKit} (w : Watch Λ A) :
      P.τ a ∘ radio w q = fun i => f (w.read i.1) + (P.τ a ∘ q) i.2 :=
    funext fun i => c.add (sm _) (rep.mem _)
  rw [code]
  apply l _ _ (c.cap g)

  intro A w y listen
  rw [← code w]
  let s := stamp Λ ∘ w.read
  have mem (i) : s i ∈ d.J.J := eq.symm ▸ stamp_mem _
  have mem' (i) : P.move (s i) ∈ (P.dial d).J.J := ⟨_,mem i,rfl⟩
  have h : P.τ a ∘ radio w q =
      fun i => a.q (P.move (s i.1) + (P.move ∘ q) i.2) := by
    funext i; rw [Function.comp_apply, radio,τ,Function.comp_apply,map_add]; rfl
  rw [h]
  apply signal_amplifies c (P.dial_good g).valid g.caps (P.push_reps (eq.symm ▸ rep)) mem'
  refine (congrArg (fun z => Heard d.D z d.t d.x y) ?_).mpr listen
  funext i
  change (P.dial d).J.catalyst.q (P.move (s i)) = d.J.catalyst.q (s i)
  rw [Mark.catalyst_q _ _ (mem' _),Mark.catalyst_q _ _ (mem _)]
  exact congrArg d.J.digit (Subtype.ext (P.move.symm_apply_apply _))

end Pasture

namespace Pasture
variable {m : Msg ι Unit M} {P : Pasture m.σ}
variable {v : Twine ι} {n : Msg ι Unit (rack m P v A Q).braid.Y}

omit [DecidableEq ι] in
lemma shape {a} (c : P.Cover d a) (hit : P.Hit n)
    (e : n.smooth = (m.pull Prod.fst).smooth) :
    let s := rack m P v A Q
    push (s.side _) (P.inlay d a n) =
      catchOn a.C (P.τ a ∘ P.mix v n) (s.mold H d.t ⊗ₑ 0) (P.amp d a) := by
  intro s
  rw [← tile_id_eq, tile_push, catchOn, tile_push, tile_tens, inlay]
  let I := (s.ctl.prod s.U).prod a.C.lab
  let N (i : I) := i.1.1.1.1
  let Y (i : I) : s.braid.Y := (i.1.1.1.2,i.1.2,i.1.1.2)
  change tile (A := (s.loom a.C.lab).reg) (fun i => ((i.2,N i),Y i)) _ = _
  erw [(hit.valid c).tile_input,mul_comm]
  refine congrArg₂ (· * ·) ?_ ?_
  · rw [tile_tens,Board.mold,tile_tens]
    change tile _ (P.b.state H n.smooth d.t) = _
    rw [e]
    have h := P.b.pull_tile_W_pad H m.smooth d.t (N := s.braid.Y) (.refl _) 0 N Y
    rw [Box.W_zero,Box.W_zero] at h
    erw [h]
    rw [mul_assoc,← zero_tens_zero H s.U s.V,tile_tens]
    exact congrArg (fun x => _ * x) (mul_comm ..)
  · refine congrArg (fun f => tile f (P.amp d a)) ?_
    funext i
    change i.2 + P.τ a (n.m (Y i)) + a.q (P.b.point n.σ (N i),0) =
      i.2 + P.τ a (n.m (Y i) + P.noise (N i))
    rw [c.add (hit.mem _) (P.noise_mem _),add_assoc]
    congr 2
    simp [τ,noise,hit.blur]

lemma hears [ReadingComparisonResults] [Duets]
    (g : d.Good w) (eq : d.J.J = Λ.ml)
    {a} (c : P.Cover d a) (hit : P.Hit n)
    (e : n.smooth = (m.pull Prod.fst).smooth)
    {z : Watch Λ A} {q : Q → GG ι} (rep : Transversal Λ.ml P.field q)
    {f : (rack m P v A Q).latch} {ρ}
    (hp : 4 * √((FinLaw.unif _).entropy (P.mix v n - fun i => radio z q (f i.1 i.2))) ≤ ρ)
    {x : State H A} {ε} (l : Flush d z x ε) :
    dist (P.finite d a (rack m P v A Q).braid n)
      ((Recipe.mk (rack m P v A Q) f).output d.t x) ≤ ρ * d.scale w + ε := by
  refine (Board.reset _ f g.geo (c.cap g) ?_ _ (shape c hit e) _ _ (η := ρ) ?_).trans
    (add_le_add le_rfl (injected g eq c rep l))
  · have := g.geo.control
    have := g.geo.split
    exact (P.b.low_state _ _ _ g.nt).tens (lowAll_zero _ _)
  · apply le_trans _ hp
    refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (ent_le _ ?_)) (by norm_num)
    have mem i : P.mix v n i ∈ P.field := add_mem (hit.mem _) (P.noise_mem _)
    have mem' i : radio z q i ∈ P.field := add_mem (rep.le (stamp_mem _)) (rep.mem _)
    intro i i' h
    simp only [Pi.sub_apply, Function.comp_apply (f := P.τ a)]
    rw [← c.sub (mem _) (mem' _),← c.sub (mem _) (mem' _)]
    exact congrArg _ h

end Pasture

omit [Fintype ι] [DecidableEq ι] in
private lemma source {m : Msg ι Unit M} (j : Bow ι) (p : Piece A j.u.A) :
    ((j.msg m).pull (Braid.side p (.all _)).y).smooth = (m.pull Prod.fst).smooth := by
  cases m with | mk σ s a => cases s <;> rfl

theorem diagramAPI [ReadingComparisonResults] [Duets] [BraidAPI] [RealAPI] :
    DiagramAPI where
  encode {ι} _ _ {M A Q Λ m} hm j {P δ} k _ hit p _ mend z _ rep f _ hp := by
    intro H d w g eq x ε l
    obtain ⟨a,c⟩ := k.cover g (eq.symm ▸ rep.le)
    let s := rack m P j.v A Q
    rw [add_mul,add_assoc, Bow.live, ← Braid.fixed g p (.all _) (j.valid hm)]
    exact (dist_triangle ..).trans (add_le_add
      (k.approx g (g.probe s.braid) (pull_valid (j.valid hm) _) mend hit c)
      (Pasture.hears g eq c hit (mend.smooth.trans (source ..)) rep hp l))

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse
