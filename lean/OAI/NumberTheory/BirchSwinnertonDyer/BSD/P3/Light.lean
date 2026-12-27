module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Prism.Slice
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Role
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Rail
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.ReelFacts
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Cast.Exit
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Refinement.Results

/-!
Laurent action of the interpolated scalars, at all cyclic levels.
-/

@[expose] public noncomputable section

/-! ## Depth on windows and on series -/

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P3.Timepiece.Escapement.Prism

open _root_.CategoryTheory CategoryTheory Limits P2 SharedCat

variable {R : Realization} [R.World] {z : ℝ} {c p : Nat.Primes} {n : ℕ}
  (A : Drama R z c p n) (B : Block z Unit) (w : Unit → Wet R p)

lemma clip_kernel {d : ℝ} (hd : 0 ≤ d)
    {a b : ℝ} (h : a ≤ b)
    (f : End (A.sheet B w (unary a (b+d) (h.trans (le_add_of_nonneg_right hd)))))
    (k : Drama.KeepsTime f () (d • (w ()).val)) :
    kernelSubobject f.coeHom =
      kernelSubobject (A.shift B w (unary_le h (le_add_of_nonneg_right hd))) := by
  have g := le_add_of_nonneg_right (a := b) hd
  have n := sub_le_self a hd
  let s := State.canvas w (unary a (b+d) (h.trans g))
  let t := State.canvas w (unary a b h)
  let u := State.canvas w (unary (a-d) b (n.trans h))
  have st : s ≤ t := State.canvas_anti _ (unary_le h g)
  have tu : t ≤ u := State.canvas_anti _ (fun _ => ⟨n,le_rfl⟩)
  have box : u.box = s.box := by
    refine Absolute.Row.ext rfl (funext fun _ => Subtype.ext ?_)
    rw [State.box_d,State.box_d,State.rim_canvas,State.rim_canvas,Rim.depth_roll,Rim.depth_roll]
    exact congrArg (· • _) (show b - (a-d) = b+d-a by ring)
  have solo (x y) : Solo (State.canvas w x) (State.canvas w y) () :=
    ⟨by simp, fun e => (e rfl).elim⟩
  have tw : u.tw - s.tw = Twist.unary () (RefinedPole.ofDuration (d • (w ()).val)) := by
    rw [(solo _ _).tw,State.rim_canvas,State.rim_canvas,Rim.pole_roll,Rim.pole_roll,
      add_sub_add_left_eq_sub, ← map_sub, ← sub_smul]
    rw [show -_ - -_ = d from show -(a-d) - -a = d by ring]
  obtain ⟨e,he⟩ := k.early (st.trans tu) box (sub_eq_iff_eq_add'.mp tw)
  have : Mono (A.arr B tu) := A.mono_suffix B tu (solo _ _) (State.canvas_live ..) (by
    rw [State.rim_canvas,State.rim_canvas,Rim.lower_roll,Rim.lower_roll])
  rw [he,kernelSubobject_comp_mono, ← A.arr_comp B st tu,kernelSubobject_comp_mono]

end BSD.P3.Timepiece.Escapement.Prism

namespace BSD.P3.Refinement

open Timepiece.Escapement Prism _root_.CategoryTheory CategoryTheory Limits P2 SharedCat FM Common.Hodge _root_.MeasureTheory MeasureTheory
  BSDSpec.Timepiece.Comb

variable {R : Realization} [R.World] {z : ℝ} {p : Nat.Primes}
variable (M : Refinement R z p p) (n : ℕ)
local notation "S" => SimpleFunc (Phase p) (WInt p n)
local notation "A" => M.drama n
local notation "E" => End (W R p n)

section Frame
variable {I : Type} [Fintype I] [LinearOrder I] (B : Block z I)
  (w : I → Wet R p) (i : I)

def lens : S →+* filters ((A).production B w) :=
  (RingHom.pi fun s => M.ψSimple n B (State.canvas_live w s i)).codRestrict _
    (fun a _ _ h => M.ψSimple_naturality n B (State.canvas_anti _ h) (State.canvas_live ..) a)

def rays : S →+* LM I E :=
  (focus _).comp (M.lens n B w i)

lemma rays_entry (a) {k j s} (l : Low s j) (h : Lit s k) :
    ((M.rays n B w i a).entry k j).coeHom =
    (A).send B w s j ≫ (M.ψSimple n B (State.canvas_live w s i) a) ≫ (A).read B w s k :=
  congrArg End.coeHom (touch_eq (M.lens n B w i a) l h)

lemma rays_crop (a) {j s x} (hx : Series.Above x j) (l : Low s j) :
    let cut := crop ((A).production B w) s
    cut ((M.rays n B w i a).act x) =
      ap (M.ψSimple n B (State.canvas_live w s i) a).coeHom (cut x) :=
  ray_crop (M.lens n B w i a) hx l

end Frame

variable (i : Axis z) (w : Wet R p)

def beam : S →+* LM Unit E :=
  M.rays n (blockAt i) (fun _ => w) ()

def beamW (r : WeilGroup p) : AInf p →+* LM Unit E :=
  (M.beam n i ((Fob.mk 0 r).wet R)).comp (payload n r)

def beamOne (r : WeilGroup p) : TiltInt p →+* LM Unit (End (W R p 1)) :=
  (M.beam 1 i ((Fob.mk 0 r).wet R)).comp (payloadOne r)

lemma beamW_teich (r : WeilGroup p) (a) :
    M.beamW 1 i r (AInf.teich a) = M.beamOne i r a :=
  congrArg (M.beam ..) (payload_teich r a)

lemma beamW_turn (r q : WeilGroup p) (a) :
    M.beamW n i (r*q) a = M.beamW n i r (q.hat a) :=
  congrArg (M.beam ..) (payload_turn n r q a)

lemma beamOne_turn (r q : WeilGroup p) (a) :
    M.beamOne i (r*q) a = M.beamOne i r (q.hatTilt a) :=
  congrArg (M.beam ..) (payloadOne_turn r q a)

lemma beam_sharp (a : S) {d : ℝ} (hd : 0 ≤ d)
    (shift : ∀ s (h : State.Live s ()), Drama.KeepsTime
      (M.ψSimple n (blockAt i) h a) () (d • w.val)) (x t) :
    let sees := Deep ((A).production (blockAt i) (fun _ => w))
    sees ((M.beam n i w a).act x) (t+d) ↔ sees x t :=
  sharp _ (M.lens n (blockAt i) (fun _ => w) () a) d hd
    (fun _ _ h => clip_kernel A (blockAt i) (fun _ => w) hd h _ (shift _ (State.canvas_live ..))) x t

lemma beamW_sharp (r : WeilGroup p) {a : TiltInt p} {d : ℝ} (ha : Tilt.v a.val = d)
    (x t) :
    let X := Fob.mk 0 r
    let sees := Deep ((A).production (blockAt i) (fun _ => X.wet R))
    sees ((M.beamW n i r (AInf.teich a)).act x) ((t+d) / X.kappa R) ↔
      sees x (t / X.kappa R) := by
  have hd : 0 ≤ d := WithTop.coe_nonneg.mp (ha ▸ (valp_nonneg p).mpr a.property)
  intro X sees
  rw [add_div]
  refine M.beam_sharp n i (X.wet R) (payload n r _) (div_nonneg hd (X.kappa_pos R).le) ?_ x _
  intro s h
  rw [div_eq_mul_inv, mul_smul, ← X.rate_eq R]
  exact M.ψW_time n (blockAt i) r h ha

end BSD.P3.Refinement

/-! ## Unary matrices throughout blocks -/

namespace BSD.P3.Refinement

open Timepiece.Escapement Prism _root_.CategoryTheory CategoryTheory Limits P2 SharedCat FM Common.Hodge _root_.MeasureTheory MeasureTheory
  BSDSpec.Timepiece.Comb

variable {R : Realization} [R.World] {z : ℝ} {p : Nat.Primes}
variable (M : Refinement R z p p) (n : ℕ)
local notation "S" => SimpleFunc (Phase p) (WInt p n)
local notation "A" => M.drama n
local notation "E" => End (W R p n)

open Cast
open scoped Classical

variable {I J : Type} [Fintype I] [LinearOrder I] [Fintype J] [LinearOrder J]
  (B : Block z I) (C : Block z J) (e : I ↪ J)

omit [Fintype I] [LinearOrder I] [Fintype J] [LinearOrder J] in
private lemma Spare.star {e : I ↪ J} {k} (h : Spare e k) (j u : J → ℤ) :
    (∀ a ∉ Set.range e, u a = j a) ↔ j k = u k := by
  constructor
  · exact fun g => (g k h.fresh).symm
  · intro g a ha
    have : a = k := not_ne_iff.mp (fun ne => ha (h.exhaust a ne))
    exact this ▸ g.symm

@[reassoc] lemma ψSimple_grow {s t} (h : B.Sub e C) (k : Wider R e s t) (i)
    (hs : s.Live i) (a) :
    M.ψSimple n B hs a ≫ ((A).grow e h k).hom =
      ((A).grow e h k).hom ≫ M.ψSimple n C ((k.live i).mpr hs) a :=
  (A).grow_gamma e h k ((M.phase_grow n e h).act i a)
    (M.ψ_live n B hs) (M.ψ_live n C ((k.live i).mpr hs))

private lemma rays_step (w : J → Wet R p)
    (h : B.Sub e C) (spot : Function.Surjective e ∨ ∃ k, Spare e k)
    (i : I) (a) :
    M.rays n C w (e i) a = onAxes e (M.rays n B (w ∘ e) i a) := by
  let F := (A).enlarge e h w
  have chem (i : I) (a : S) {x y} (p : Pad e passive x y) hx hy :
      (M.ψSimple n B (s := State.mount (w ∘ e) x) (i:=i) hx a).coeHom ≫ F.go p =
        F.go p ≫ (M.ψSimple n C (s := State.mount w y) (i:=e i) hy a).coeHom :=
    M.ψSimple_grow n B C e h (mount_wider e w p) i hx a
  ext u j
  rw [Calculus.onAxes_entry]
  let s := both j u
  let G := (A).production C w
  let H := (A).production B (w ∘ e)
  let b (y) (hy : (y (e i)).live) : G.obj y ⟶ G.obj y :=
    M.ψSimple n C (s := State.mount w y) (i:=e i) hy a
  let v : H.obj (screen (s ∘ e)) ⟶ H.obj (screen (s ∘ e)) := (M.ψSimple n B (State.canvas_live (w ∘ e) (s ∘ e) i) a).coeHom
  change G.send s j ≫ b _ trivial ≫ G.read s u =
    @ite _ _ (Classical.propDecidable _) (H.send (s ∘ e) (j ∘ e) ≫ v ≫ H.read (s ∘ e) (u ∘ e)) 0
  rcases spot with sur | ⟨k,kspot⟩
  · let p : Pad e passive (screen (s ∘ e)) (screen s) := ⟨fun _ => rfl,fun _ n => (n (sur _)).elim⟩
    have c : F.go p ≫ b _ trivial = v ≫ F.go p := (chem i a p trivial trivial).symm
    rw [ite_eq_left (fun _ n => (n (sur _)).elim), ← F.send_onto sur s j p, Category.assoc,
      ← Category.assoc (F.go p), c, Category.assoc, F.read_onto sur]
  · simp only [Spare.star kspot]
    refine F.coeff kspot i s b ?_ v (fun p hy => (chem i a p trivial hy).symm) j u (both_left j u k)
    intro y z hy hz f
    exact (M.ψSimple_naturality n C (State.mount_mono w f) (i:=e i) hy a).symm

lemma rays_axis (w : I → Wet R p) (i : I) (a) :
    M.rays n B w i a = onAxes (oneRole i) (M.beam n (B.k i) (w i) a) := by
  induction h : Fintype.card I using Nat.strong_induction_on generalizing I with
  | h m ih =>
    by_cases hy : ∀ j : I, i = j
    · exact M.rays_step n _ B _ w (blockAt_sub B i) (.inl fun j => ⟨(),hy j⟩) () a
    obtain ⟨j,ne⟩ := not_forall.mp hy
    let e : {k // k ≠ j} ↪ I := Function.Embedding.subtype _
    let C : Block z {k // k ≠ j} := ⟨e.trans B.k,B.s,fun k => B.mem (e k)⟩
    have s : C.Sub e B := ⟨le_rfl,fun _ => rfl⟩
    have k : Spare e j := ⟨fun ⟨k,eq⟩ => k.prop eq, fun _ ne => ⟨⟨_,ne⟩, rfl⟩⟩
    refine (M.rays_step n C B e w s (.inr ⟨j,k⟩) ⟨i,ne⟩ a).trans ?_
    have l : Fintype.card {k // k ≠ j} < m := by
      rw [← h]
      exact Fintype.card_subtype_lt (x:=j) (fun h => h rfl)
    rw [ih _ l C _ _ rfl, ← LM.onAxes_trans]
    rfl

end BSD.P3.Refinement

end OAI.NumberTheory.BirchSwinnertonDyer
