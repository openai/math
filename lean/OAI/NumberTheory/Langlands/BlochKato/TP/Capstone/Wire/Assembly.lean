module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.Wire.Lift
public import OAI.NumberTheory.Langlands.BlochKato.TP.Octave.Half

/-! # Claim altogether -/

@[expose] public section

noncomputable section
open Set Filter
open scoped ENNReal

namespace OAI.NumberTheory.Langlands.BlochKato.TP

namespace Capstone.Wire

open Studio

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
variable {D : Cadre K} {dye : D.Pigment} (B : Braid D dye) (T : TanShift D.E)

variable {z n C : ℕ} {d : ℕ →₀ Pole K}

lemma along_fugue {B : Braid D dye} (r : B.Fugue T z n C)
    [NeZero n] (hd : d z = 0) (h : Covers (B.alto d) T)
    (v : T.copy ((D.tower d).V (n^1))) :
    ∃ x ∈ net (B.bass d) T, T.extend ((D.tower d).proj (n^1)) x = v := by
  obtain ⟨e,he⟩ := r.residue hd 1
  obtain ⟨u,rfl⟩ := T.extend_surjective (f := e.toLinearMap) e.surjective v
  obtain ⟨x,hx,bx⟩ := h (n^1) (T.extend (LinearMap.fst ..) u)
  obtain ⟨y,hy,by'⟩ := h (n^1) (T.extend (LinearMap.snd ..) u)
  refine ⟨T.extend (r.f d) x + T.extend (r.g d) y,?_,?_⟩
  · obtain ⟨w,hw⟩ := r.iso hd
    let xy := fun i => cond i y x
    let a (i) : (B.keys.cloud T d).tame := ⟨(B.alto d).lat T (xy i), by cases i; exact hx; exact hy⟩
    have t := (w a).prop
    rw [hw,r.lat hd xy] at t
    exact t
  · rw [T.extend_eq_iff] at bx by' ⊢
    filter_upwards [bx,by',T.rep_extend (r.f d) x,T.rep_extend (r.g d) y,
      T.rep_extend (LinearMap.fst ..) u,T.rep_extend (LinearMap.snd ..) u,
      T.rep_extend e.toLinearMap u,
      T.rep_add (T.extend (r.f d) x) (T.extend (r.g d) y)] with i a b f g c k l s
    rw [l,s,f,g,← he,a,b,c,k]
    rfl

lemma fresh (sp : {z | D.b z = 1}.Infinite) (d : ℕ →₀ Pole K) :
    ∃ z, D.b z = 1 ∧ d z = 0 := by
  obtain ⟨z,hz,h⟩ := sp.exists_notMem_finset d.support
  exact ⟨z,hz, by simpa using h⟩

variable (sp : {z | D.b z = 1}.Infinite) (cross : B.Crossed T)
include sp cross

lemma covers_bass (h : Covers (B.alto d) T) : Covers (B.bass d) T := by
  intro m _ v
  obtain ⟨z,hz,hd⟩ := fresh sp d
  obtain ⟨_,_,f⟩ := cross (2*m) (by have := NeZero.pos m; omega) (dvd_mul_right ..)
  obtain ⟨f⟩ := f z hz
  obtain ⟨y,rfl⟩ := T.extend_surjective ((B.bass_ok d).onto m) v
  let n := (2*m)^1
  obtain ⟨x,hx,e⟩ := along_fugue T f hd h (T.extend ((D.tower d).proj n) y)
  have hm : m ∣ n := by unfold n; simp
  have factor : (D.tower d).proj m = (D.tower d).red hm ∘ₗ (D.tower d).proj n :=
    LinearMap.ext fun _ => (BellTower.red_proj _ _ _).symm
  exact ⟨x,hx,by rw [factor,T.extend_comp_apply,T.extend_comp_apply,e]⟩

theorem assembly (elliptic : B.Endorsed T) (simple : B.Tuned T)
    (sm : ∀ d m [NeZero m] x, x ∈ B.sm d m m) :
    Warranty B T where
  elliptic := elliptic
  simple := simple
  alto d := gauge _ T (B.alto_ok d) (covers_of_small _ T (B.alto_ok d) (sm d))
  bass d := gauge _ T (B.bass_ok d) (covers_bass B T sp cross
    (covers_of_small _ T (B.alto_ok d) (sm d)))
  small := sm
  round d x := by
    rw [← B.alto_C d]
    exact round _ T (B.alto_ok d) (sm d) x
  spare := sp
  compare := cross
  half {d i a} h ha hw := by
    obtain ⟨z,hz,hd⟩ := fresh sp d
    obtain ⟨_,_,f⟩ := cross 2 le_rfl dvd_rfl
    obtain ⟨f⟩ := f z hz
    obtain ⟨e,-⟩ := f.iso hd
    obtain ⟨t⟩ := simple.toSounds.double h ha hw
    exact ⟨e.symm.trans t⟩

end Capstone.Wire
end OAI.NumberTheory.Langlands.BlochKato.TP
