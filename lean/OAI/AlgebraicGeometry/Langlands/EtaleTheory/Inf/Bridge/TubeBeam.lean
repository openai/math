module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Inf.Bridge.Continuous
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Inf.Bridge.Relay
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Inf.Bridge.Integral
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Inf.Coefficient
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Inf.Perfect
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Inf.Localization

/-!
# Infinitesimal beams
-/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Inf.Bridge
open CategoryTheory

variable {O R Ω : Type} [CommRing O] [CommRing R] [Field Ω]
  (u : O →+* R) (x : R →+* Ω)
  (A : AffCoeff O)

abbrev port (D : Patch x.range) := (coeff x D).comp u

@[instance_reducible]
def live : Beam x.range where
  c D := A.val (port u x D)
  r h := A.r _ (inj h)
  r_id _ := A.r_id _
  r_r {D _ _} h k := A.r_r (port u x D) (inj h) (inj k)

def stream {A B : AffCoeff O} (f : A.Hom B) :
    (live u x A).Hom (live u x B) where
  app D := f.app (port u x D)
  comm {D _} h := f.natural (port u x D) (inj h)

variable (s : O) (d : ℕ)

lemma continuous_box : (live u x (Inf.coeff s d)).Continuous := by
  apply Beam.continuous
  · intro D i z
    obtain ⟨t,g,h⟩ := Env.exists_lift (port u x D) (entry s d _ i z)
    obtain ⟨E,_,r⟩ := upper D (low D) t g
    obtain ⟨w,e⟩ := h (port u x E.val) (inj E.property.1) (fun _ ↦ rfl) r
    exact ⟨E,⟨w⟩,congrArg ULift.up e⟩
  · intro D i E z hz
    obtain ⟨t,g,h⟩ := Env.detect (port u x E.val) (port u x D)
      (inj E.property.1) (fun _ ↦ rfl) (entry s d _ i z) (congrArg ULift.down hz)
    obtain ⟨F,j,r⟩ := upper D E t g
    exact ⟨F,j,congrArg ULift.up (h (port u x F.val) (inj F.property.1)
      (fun _ ↦ rfl) r (Subring.inclusion_injective _)
      (inj j) (fun _ ↦ rfl) rfl)⟩

lemma continuous_gr : (live u x (gr s d)).Continuous :=
  Beam.ker (stream u x (injectGr s d)) (stream u x (dropGr s d))
    (fun _ ↦ ses s d _) (continuous_box u x s _) (continuous_box u x s _)

lemma continuous_residue : (live u x (residue s)).Continuous := by
  apply Beam.continuous
  · intro D i z
    cases i
    · rcases z with ⟨z⟩
      obtain ⟨a,rfl⟩ := Red.surj s (port u x D) z
      obtain ⟨E,_,r⟩ := upper D (low D) _ (Set.finite_singleton a)
      obtain ⟨b,rfl⟩ := r (Set.mem_singleton a)
      exact ⟨E,⟨Red.mk s (port u x E.val) b⟩,rfl⟩
    · exact ⟨low D,0,rfl⟩
  · intro D i E z hz
    cases i
    · rcases z with ⟨z⟩
      obtain ⟨a,rfl⟩ := Red.surj s (port u x E.val) z
      have h : Red.mk s (port u x D) (inj E.property.1 a) = 0 :=
        congrArg ULift.down hz
      obtain ⟨b,hb⟩ := (Red.mk_eq_zero ..).mp h
      obtain ⟨F,j,r⟩ := upper D E _ (Set.finite_singleton b)
      obtain ⟨c,rfl⟩ := r (Set.mem_singleton b)
      have k : Red.mk s (port u x F.val) (inj (show E.val ≤ F.val from j) a) = 0 :=
        (Red.mk_eq_zero ..).mpr ⟨c,Subtype.ext (congrArg (fun a : D.val ↦ a.val) hb)⟩
      exact ⟨F,j,congrArg ULift.up k⟩
    · exact ⟨E,le_rfl,rfl⟩

def modOut : (Integral.Z x.range).Hom (live u x (residue s)) where
  app D := Cx.oneMap (Ladder.lift (Red.mk s (port u x D)).toAddMonoidHom)
  comm _ i := by cases i <;> intros <;> rfl

lemma mod_ses (m : ℕ) [CharZero Ω] (hm : m ≠ 0) (e : s = m) (D) :
    Cx.SES ((Integral.times x.range m).app D) ((modOut u x s).app D) := by
  have p : (port u x D) s = m := e ▸ map_natCast _ _
  intro i
  cases i
  · have eq (a : D.val) :
        Red.mk s (port u x D) a = 0 ↔ ∃ b, m • b = a := by
      rw [Red.mk_eq_zero,p]
      exact exists_congr fun b ↦ by rw [nsmul_eq_mul]; exact eq_comm
    constructor
    · rintro ⟨a⟩ ⟨b⟩ g
      have e : m • a = m • b := congrArg ULift.down g
      rw [nsmul_eq_mul,nsmul_eq_mul] at e
      exact congrArg ULift.up (mul_left_cancel₀ (Nat.cast_ne_zero.mpr hm) e)
    · rintro ⟨a⟩
      constructor
      · intro h
        obtain ⟨b,e⟩ := (eq a).mp (congrArg ULift.down h)
        exact ⟨⟨b⟩,congrArg ULift.up e⟩
      · rintro ⟨⟨b⟩,h⟩
        exact congrArg ULift.up ((eq a).mpr ⟨b,congrArg ULift.down h⟩)
    · rintro ⟨z⟩
      obtain ⟨a,rfl⟩ := Red.surj _ _ z
      exact ⟨⟨a⟩,rfl⟩
  · exact ⟨fun _ _ _ ↦ rfl, fun _ ↦ ⟨fun _ ↦ ⟨0,rfl⟩,fun _ ↦ rfl⟩, fun _ ↦ ⟨0,rfl⟩⟩

lemma residue_dk (m : ℕ) [CharZero Ω] (hm : m ≠ 0) (e : s = m)
    (h : ∀ n, Function.Bijective (fun z : Riemann.H x.range n ↦ m • z)) :
    (live u x (residue s)).dk.QI :=
  Integral.modulo _ (mod_ses u x s m hm e) h

def flower (b : Bud s d u) (D) :=
  b.push (port u x D) (coeff x D) (fun _ ↦ rfl)

def bloom (b : Bud s d u) : (live u x (residue s)).Hom (live u x (gr s d)) where
  app D := (flower u x s d b D).sprout
  comm {D E} h i z := by
    cases i with
    | zero =>
      have eq : (flower u x s d b D).push (port u x E) (inj h) (fun _ ↦ rfl) =
          flower u x s d b E :=
        b.push_comp _ _ _ (fun _ ↦ rfl) _ (fun _ ↦ rfl) (fun _ ↦ rfl)
      have r := (flower u x s d b D).commute (port u x E) (inj h) (fun _ ↦ rfl) z.down
      rw [eq] at r
      exact r
    | succ _ => rw [show z = 0 from rfl,map_zero,map_zero,map_zero,map_zero]

lemma gr_dk (b : Bud s d u) (r : (live u x (residue s)).dk.QI)
    (t : (flower u x s d b (root _)).sprout.QI)
    (q : ∀ (v : ValuationSubring Ω) (m : x.range ≤ v.toSubring),
      (flower u x s d b ⟨_,m⟩).sprout.QI) :
    (live u x (gr s d)).dk.QI :=
  Beam.transfer (bloom u x s d b) t
    (Beam.continuous_val (bloom u x s d b) (continuous_residue u x s) (continuous_gr u x s d) q).total r

lemma box0 {T : Type} [CommRing T] (y : O →+* T) (i) :
    Subsingleton ((box s 0 y).X i) :=
  ⟨fun _ _ ↦ (entry s 0 y i).injective (Subsingleton.elim _ _)⟩

lemma box_dk (h : ∀ j, (live u x (gr s j)).dk.QI) :
    (live u x (Inf.coeff s d)).dk.QI := by
  induction d with
  | zero =>
    refine Beam.of_rigid _ (fun D ↦ Cx.Hom.qi_of_bijective _ fun i ↦ ?_)
    exact ⟨fun _ _ _ ↦ (box0 s _ _).elim .., fun _ ↦ ⟨0,(box0 s _ _).elim ..⟩⟩
  | succ d ih =>
    exact Beam.extension (stream u x (injectGr s d)) (stream u x (dropGr s d))
      (fun _ ↦ ses s d _) (h d) ih

def toLive : (watch x (A.extend.pull (sp u))).Hom (live u x A) where
  app D := A.ev (port u x D)
  comm {D _} h := A.ev_r (port u x D) (inj h)

lemma Beam.reflect {S : Subring Ω} {A B : Beam S}
    (f : A.Hom B) (h : ∀ D, (f.app D).QI) (b : B.dk.QI) : A.dk.QI := by
  apply (f.total_qi h).of_comp
  have e : f.lim.total.comp A.dk = B.dk.comp (f.app (root _)) := by
    ext; exact f.lim_dk ..
  rw [e]
  exact b.comp (h _)

lemma watch_dk (h : (live u x A).dk.QI) :
    (watch x (A.extend.pull (sp u))).dk.QI :=
  Beam.reflect (toLive u x A) (fun _ ↦ A.ev_qi _) h

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Inf.Bridge

