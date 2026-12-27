module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Tame.Reef.Hoist

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Tame.Reef.Touch
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Return
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Diff
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GalDescent

/-!
# Point specialization

Transfer the traced unit cup's edge to the value at a complex point.
* The sum of Hilbert symbols on the fibre is a talk on the
  negative echo of a nibble, using Returns.
* Upon taking differences of points, we can switch this nibble
  to one coming from the multiplication canopy.
* The negative echo of that nibble is the cup with a Kummer class.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P6.Tame.Reef
open _root_.CategoryTheory CategoryTheory AlgebraicGeometry Plate Common Spray Sing Esis
open scoped Common.Analytic

variable {U X : QP ℚ} {E : EC ℚ}
variable {i : U ⟶ E.qp} {f : X ⟶ U} {a b : X ⟶ QP.gm ℚ}

open Filter _root_.Matrix Matrix
open scoped LocalNorm Bay
variable {q : Nat.Primes} {L : Bay q}
variable {σ : Letters (FF E)} {k : FF E →+* Ω q}
variable {x : U.pt here} {S : Set ℂ}

def spin (L : Bay q) : GalAbs L →* Knob := wheel.comp L.act.toMonoidHom

lemma beam_spin (g : GalAbs L) (z) :
    (spin L g).ring (beam q z) = beam q (L.act g z) := turn ..

abbrev tower (E : EC ℚ) (N : ℕ) [NeZero N] : Canopy Vista.qq E.qp := E.leafCanopy Vista.qq N

def Still (L : Bay q) (x : U.pt here) := ∀ g, (spin L g).on U x = x

lemma Touch.still (t : Touch i f a b σ k L x S) : Still L x :=
  fun g ↦ t.base _ (act_mem g)

section
variable {N : ℕ} [NeZero N]

lemma angle : beam q (zeta q N) = ZMod.stdAddChar (1 : ZMod N) := by
  rw [zeta, compat, bettiRoot_complex, stdAddChar_one]

private lemma steady (w : L.μ N) (g : GalAbs L) :
    cycTw ℚ N (spin L g).res = 1 := by
  apply ZMod.injective_stdAddChar
  nth_rw 1 [← mul_one (cycTw _ _ _)]
  rw [← Vista.Turn.ring_stdAddChar, ← angle (q := q), beam_spin, L.act_fix _ w]

private lemma note (d : Chime N a (spin L) (fun z : Fib f x ↦ z.1) (fun _ z ↦ z))
    (z : Fib f x) : L.Note ((beam q).symm (pointVal a z)) (fun g ↦ d.tag g z) := by
  refine ⟨(beam q).symm (d.root z), by rw [← map_pow, d.pow]; rfl, fun g ↦ (beam q).injective ?_⟩
  rw [map_pow, angle, ← stdAddChar_mul, mul_one, d.std,
    map_div₀, ← beam_spin, RingEquiv.apply_symm_apply]

variable {P : Canopy Vista.qq U}

abbrev Sound (P : Canopy Vista.qq U) (N : ℕ) :=
  GalAbs ℚ → Nibble Vista.qq P.p (ZMod N)

def bell (T : Sound P N) (hx : Still L x) (v : Vet P x) : QModZ :=
  Br.talk L.emb N (fun g h ↦
    -(v.fly hx g).echo (v.fly hx (g*h)) (T (spin L g).res))

private lemma sonorous (hf : f.IsEtCover) (w : L.μ N)
    {e} (hs : Returns P f a b (fun _ ↦ 1) (cycTw ℚ N * cycTw ℚ N) e) :
    ∃ T : Sound P N, (∀ g, P.Hears (T g) (e g)) ∧
      ∀ {k x S} (t : Touch i f a b σ k L x S) (v : Vet P x),
        sounding L N f a b x = bell T t.still v := by
  obtain ⟨T, -, hears, ret⟩ := hs
  refine ⟨T, hears, fun {k x S} t v ↦ ?_⟩
  have := fin hf x
  let := Fintype.ofFinite (Fib f x)
  have label : Vet.Labels Vista.qq f x (fun z : Fib f x ↦ z.1) :=
    ⟨Subtype.val_injective, fun z ↦ ⟨fun h ↦ ⟨⟨_, h⟩, rfl⟩, by rintro ⟨u, rfl⟩; exact u.2⟩⟩
  obtain ⟨d, c, β, -, eq⟩ := ret _ t.still v (σ := fun _ z ↦ z) label
    (fun g z ↦ t.points _ (act_mem g) z)
  rw [sounding, finsum_eq_sum_of_fintype]
  simp_rw [fun z ↦ w.talk (t.has a z) (t.has b z) (note d z) (note c z)]
  rw [← map_sum]
  refine Br.talk_congr _ _ _ _ (fun g ↦ β (v.fly t.still g)) ?_ (fun g h ↦ ?_)
  · refine IsLocallyConstant.comp (f := fun g ↦ v.fly t.still g) ?_ β
    rw [IsLocallyConstant.iff_eventually_eq]
    intro g
    exact (((spin_lc v.v).comp_continuous L.act.continuous).eventually_eq g).mono
      (fun _ h ↦ Vet.ext h)
  · simp only [Finset.sum_apply, w.cyc]
    exact sub_eq_iff_eq_add'.mpr (by
      simpa only [MonoidHom.mul_apply, steady w, mul_one, finsum_eq_sum_of_fintype]
        using! eq g h)

private lemma switch {y : U.pt here} (T T' : Sound P N) {e : GalAbs ℚ → U.B here (ZMod N)}
    (h : ∀ g, P.Hears (T g) (e g)) (h' : ∀ g, P.Hears (T' g) (e g))
    (hx : Still L x) (hy : Still L y) (v : Vet P x) (w : Vet P y)
    (j : Joined v.v w.v) :
    bell T hx v - bell T hy w = bell T' hx v - bell T' hy w := by
  unfold bell
  rw [← map_sub, ← map_sub]
  refine congrArg _ (funext fun g ↦ funext fun k ↦ ?_)
  have hears := (h (spin L g).res).sub (h' (spin L g).res)
  rw [sub_self] at hears
  have eq := hears.echo_rigid (v.fly hx g) (v.fly hx (g*k))
    (w.fly hy g) (w.fly hy (g*k))
    ((spin L g).joined j) ((spin L (g*k)).joined j)
  simp only [Pi.sub_apply]
  have ab {a b c d : ZMod N} (h : a - c = b - d) : -a - -b = -c - -d := by linear_combination -h
  exact ab eq

end

abbrev castBeam : E.pts (Ω q) →+ E.pt here :=
  E.map (beam q).toRingHom (Subsingleton.elim ..)

lemma cast_sail (g : GalAbs L) (d : E.pts (Ω q)) :
    castBeam (sail E q (L.act g) d) = (spin L g).on E.qp (castBeam d) := by
  change E.map _ _ (E.map _ _ _) = E.map (spin L g).ring (spin L g).comp_emb (E.map _ _ _)
  rw [GS.map_map, GS.map_map]
  exact E.map_congr (RingHom.ext (fun _ ↦ (beam_spin g _).symm)) _

variable {p : Nat.Primes} {n : ℕ}
local notation "N" => p.val ^ n
local notation "r" => PadicInt.toZModPow (p := p.val) n

variable {y : GalAbs ℚ → Col E p} {P : Canopy Vista.qq U}

private lemma reach (x : E.pt here) : ∃ d : E.pts (Ω q), castBeam d = x :=
  ⟨E.map (beam q).symm.toRingHom (Subsingleton.elim ..) x,
    (E.map_map_eq (RingHom.ext (beam q).apply_symm_apply) _).trans (E.map_id x)⟩

private lemma depth (t : Touch i f a b σ k L x S)
    {T : Sound (tower E N) N}
    (hears : ∀ g, (tower E N).Hears (T g) (E.port here _ (r ∘ y g)))
    (l : P.Lift (tower E N) i) (v : Vet P x) :
    ∃ j, Jack E p n L (visit E q k) j ∧
      bell (fun g ↦ (T g).pull l.box) t.still v = tide E p (y ∘ (ratPlace q).loc) n L j := by
  obtain ⟨d, ed⟩ := reach (q := q) (E := E) (v.send l).v
  have inj : Function.Injective (castBeam (E := E) (q := q)) := E.map_injective ..
  have cast : castBeam (visit E q k) = i.hom.app here x :=
    (E.map_map_eq (i := k) rfl _).trans t.land.symm
  have dN : N • d = visit E q k := inj (by
    rw [map_nsmul, ed, cast]; exact (v.send l).eqn)
  let u g := sail E q (L.act g) d
  have turn (g) : castBeam (u g) = ((v.fly t.still g).send l).v := by
    rw [cast_sail, ed]
    exact l.turn ..
  have stable g : N • u g = visit E q k := inj (by
    rw [map_nsmul, turn, cast]; exact ((v.fly t.still g).send l).eqn)
  choose j ej using fun g h ↦ toe_exists E p n (u (g*h) - u g)
    (by rw [smul_sub, stable, stable, sub_self])
  refine ⟨j, ⟨d, dN, ej⟩, congrArg (Br.talk ..) (funext fun g ↦ funext fun h ↦ ?_)⟩
  rw [Vet.echo_pull, show (spin L g).res = (ratPlace q).loc (L.act g) from wheel_res _]
  refine E.mast_read (hears _) _ _ _ ?_
  erw [← turn, ← turn, ← map_sub, ← ej]
  exact E.map_map_eq (RingHom.ext compat) _

lemma level {hf : f.IsEtCover} (hc : ConnectedSpace (U.pt here))
    (flo : Floats i hf a b y) (w : L.μ N)
    {k' x' S'} (t : Touch i f a b σ k L x S) (s : Touch i f a b σ k' L x' S') :
    ∃ j, Jack E p n L (visit E q k - visit E q k') j ∧
      sounding L N f a b x - sounding L N f a b x' = tide E p (y ∘ (ratPlace q).loc) n L j := by
  obtain ⟨P, ret, ⟨l⟩⟩ :=
    ((flo n).returns_one.and ((tower E N).eventually_lift i)).exists
  obtain ⟨T, hears, ring⟩ := sonorous (σ := σ) (i := i) hf w ret
  have mast (g) : ∃ W, (tower E N).Hears W (E.port here _ (r ∘ y g)) :=
    E.exists_mast_hears ..
  choose W hears' using mast
  obtain ⟨v⟩ : Nonempty (Vet P x) := inferInstance
  obtain ⟨v', j⟩ := v.exists_joined hc x'
  rw [ring t v, ring s v', switch T (fun g ↦ (W g).pull l.box) hears
    (fun g ↦ (hears' g).pull l) _ _ _ _ j]
  obtain ⟨d, hd, ed⟩ := depth t hears' l v
  obtain ⟨c, hc, ec⟩ := depth s hears' l v'
  exact ⟨d-c, hd.sub hc, by rw [ed, ec, tide_sub]⟩

public theorem Hoist.edge {c : ℕ} {hf : f.IsEtCover}
    (h : Hoist i f a b σ c) (hc : ConnectedSpace (U.pt here)) (bare : Bare q f a b)
    (flood : Flood E p q (y ∘ (ratPlace q).loc)) (flo : Floats i hf a b y) :
    Edge E p q σ (y ∘ (ratPlace q).loc) := by
  have pos := pow_pos (Nat.factorial_pos c) 2
  refine ⟨flood, h.dry bare, c.factorial ^ 2 * 2, by omega, fun n L _ w j k hj hk ↦ ?_⟩
  obtain ⟨M, l, sm, le, x, z, S, R, t, s⟩ := h.pair hf L j k hj hk
  obtain ⟨d, hd, ed⟩ := level hc flo (w.mono l) t s
  refine ⟨M, l, sm, by omega, d, hd, ?_⟩
  rw [mul_smul, mul_smul, smul_sub (2 : ℕ), t.eval hf (w.mono l), s.eval hf (w.mono l),
    ← smul_sub, ed]

end BSD.P6.Tame.Reef

namespace BSD.P6.Tame
open _root_.CategoryTheory CategoryTheory AlgebraicGeometry Plate Common Spray Sing Esis
open scoped Common.Analytic

/-- Criterion on a pair of units with trace. A common list σ suffices
for all tests and edges. More precisely, use `Reef.hoist` and
`Reef.Hoist.edge`: σ enjoys a total-symbol identity. -/
public theorem reef {U X : QP ℚ} {E : EC ℚ} {i : U ⟶ E.qp}
    [IsOpenImmersion i.hom.scheme.left] (hc : ConnectedSpace (U.pt here))
    {f : X ⟶ U} {hf : f.IsEtCover} {a b : X ⟶ QP.gm ℚ} :
    ∃ σ, ∀ q : Nat.Primes, Bare q f a b → ∀ p : Nat.Primes, ∀ y : GalAbs ℚ → Col E p,
      Flood E p q (y ∘ (ratPlace q).loc) → Floats i hf a b y →
      Edge E p q σ (y ∘ (ratPlace q).loc) := by
  obtain ⟨σ, c, h⟩ := Reef.hoist i hc.toNonempty hf a b
  exact ⟨σ, fun _ hb _ _ ↦ h.edge hc hb⟩

end BSD.P6.Tame

end OAI.NumberTheory.BirchSwinnertonDyer
