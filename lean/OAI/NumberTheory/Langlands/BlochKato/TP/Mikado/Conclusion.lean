module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Mikado.Notes.Tune
public import OAI.NumberTheory.Langlands.BlochKato.TP.Mikado.School.Singing
public import OAI.NumberTheory.Langlands.BlochKato.TP.Mikado.Silence
public import OAI.NumberTheory.Langlands.BlochKato.TP.Mikado.Saturation

/-!
# Saturated canonical finite comparison

At saturation of ranks, we have the following unique chain:

* Notes→Selmer: project arithmetic cocycles; kernel arch invariant
  supplied by y;
* Notes amplify to Exam via actual evaluation;
* Exam iso band H: actual thermal descent of the bridge f;
* Selmer amplify to shaved day image;
* shaving H corresponds to projection on amplified Notes.

The parameters of `Conclusion` include all geometric choices,
the trial and its period data, and the particular bridge.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Mikado

open CMP Tower Notes Function
open scoped ENNReal

section
variable {R X Y : Type} [Ring R] [AddCommGroup X] [AddCommGroup Y] [Module R X] [Module R Y]

def peel (H : Submodule R X) (q : X →ₗ[R] Y) : H →ₗ[R] H.map q :=
  q.restrict (fun _ h => ⟨_,h,rfl⟩)

lemma peel_surjective (H : Submodule R X) (q : X →ₗ[R] Y) : Surjective (peel H q) := by
  rintro ⟨_,x,hx,rfl⟩; exact ⟨⟨x,hx⟩,rfl⟩
end

namespace School

variable [PeriodRings]
variable {E : Point} {Ω : Type} {U : Ultrafilter Ω} {α : Ω → ℝ≥0∞} {μ : Ω → Cardinal.{0}}
variable {p : ℕ} [Fact p.Prime] {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
  {S : Finset (Place ℚ)} {W : Nominal E.R}
  {B : Album W} {s : Arcs p ι κ} {I : Ink p ι κ} {v : ↥S} {h : ℝ} {J : Finset ℕ}
  (r : School B s I v h J)
  (w : ↥S) (P : Point.Transfer (fun _ => E) U α μ) (k : Ω → ℕ)
  {X : Tower E.R} (H : Submodule P.target.R (scan P k X))
  {Y : Type} [AddCommGroup Y] [Module P.target.R Y]
  (q : scan P k X →ₗ[P.target.R] Y) (f : r.papers.L p →ₗ[E.R] X.L p)

structure Portrait where
  proj : Notes s v →ₗ[ℚ_[p]] s.sel
  tuned : Tuned w proj
  song : r.Song P k
  sings : r.Sings P k song
  full : song.Full
  bridge : scan P k r.papers ≃ₗ[P.target.R] H
  descends : Descends P k f (H.subtype ∘ₗ bridge.toLinearMap)
  day : Columns P.target.R ℚ_[p] s.sel (scan P k r.amps) (H.map q)
  full_day : day.Full
  commutes : song.Square day proj (peel H q ∘ₗ bridge.toLinearMap)

structure Conclusion : Prop where
  amps_length : P.target.length (scan P k r.amps) = 1
  exists_portrait : Nonempty (r.Portrait w P k H q f)
  unique : Subsingleton (r.Portrait w P k H q f)

variable {r w P k H q f} (d : Optic p P k) (m : r.Small)
include d m

lemma portrait_unique (hx : X.Thin p) :
    Subsingleton (r.Portrait w P k H q f) := by
  constructor
  rintro ⟨π,hπ,a,ha,_,b,hb,c,_,hc⟩ ⟨π',hπ',a',ha',_,b',hb',c',_,hc'⟩
  obtain rfl := hπ.unique hπ'
  obtain rfl := ha.unique m d ha'
  obtain rfl : b = b' := LinearEquiv.ext fun x =>
    Subtype.ext (DFunLike.congr_fun (hb.unique d m.papers hx hb') x)
  obtain rfl := hc.unique hπ.surj hc'
  rfl

/-- Bridge sends reflections to zero after shaving. -/
def QuietBridge {X Y : Tower E.R} (r : School B s I v h J) (w : ↥S) (g : X ⟶t Y)
    (f : r.papers.L p →ₗ[E.R] X.L p) :=
  ∀ z, r.operates.Reflected r.scene v r.good J w z → g.L p (f z) = 0

omit [PeriodRings] in
lemma quiet_song {Y : Tower E.R} (hy : Y.Thin p) (g : X ⟶t Y) (h : r.QuietBridge w g f)
    {a : r.Song P k} (ha : r.Sings P k a)
    {l} (dl : Descends P k f l) {x} (hx : Silent s v w x) (y) :
    scanned P k g (l (a.e x y)) = 0 := by
  obtain ⟨n,b,e⟩ := Notes.dense x
  change b.val = p^n • x at e
  have hb : Silent s v w b.val := e.symm ▸ hx.nsmul (p^n)
  have z := dl.kill d m.amps hy (r.recite b) g (fun t => h _ (r.reflects b hb t)) y
  have hplay : scanned P k (r.recite b) = a.e b.val := (ha.integer b).symm
  rw [hplay,e,map_nsmul,LinearMap.smul_apply,map_nsmul,map_nsmul] at z
  exact (d.free hy n).1 (by rw [map_zero]; exact z)

theorem conclusion {D : Blades E.R} (valid : D.Valid p)
    {Y : Tower E.R} (hy : Y.Thin p) (g : D.T ⟶t Y) (pitch : Pitch s v w)
    (f : r.papers.L p →ₗ[E.R] D.T.L p)
    (cover : (D.L p).K ≤ f.range) (quiet : r.QuietBridge w g f)
    (rate : B.rate S h v I J = s.height + (s.plus : ℝ))
    (sat : P.target.length (test P k D) = (s.height : ℝ≥0∞) + s.plus)
    (sat_day : P.target.length ((test P k D).map (scanned P k g)) = s.height) :
    r.Conclusion w P k (test P k D) (scanned P k g) f := by
  have ef : P.target.length (test P k D) = P.target.length (scan P k r.papers) := by
    rw [sat, m.length_papers d, rate, ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
  obtain ⟨π,hπ⟩ := pitch.tuned
  obtain ⟨a,ha⟩ := exists_song m d
  have := pitch.finite_notes
  have fa := ha.full m d (by rw [rate,pitch.finrank_notes,Nat.cast_add])
  obtain ⟨b,hb⟩ := test_equiv d valid m.papers f cover ef
  let t := peel _ (scanned P k g) ∘ₗ b.toLinearMap
  have hk (x) (hx : π x = 0) (y) : t (a.e x y) = 0 :=
    Subtype.ext (quiet_song d m hy g quiet ha hb (hπ.quiet x hx).1 y)
  obtain ⟨c,hc⟩ := Columns.descent hπ.surj hk
  have := pitch.finite_sel
  have amp := m.length_amps d
  have surj : Surjective t := (peel_surjective (test P k D) (scanned P k g)).comp b.surjective
  have fc := c.full_of_spans (d.stone m.amps) amp sat_day (hc.spans surj fa)
  exact ⟨amp, ⟨π,hπ,a,ha,fa,b,hb,c,fc,hc⟩, portrait_unique d m valid.T⟩

end School
end OAI.NumberTheory.Langlands.BlochKato.TP.Mikado
