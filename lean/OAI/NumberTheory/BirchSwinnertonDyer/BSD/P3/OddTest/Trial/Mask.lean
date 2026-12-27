module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.OddTest.Plain
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Trim
public import OAI.NumberTheory.BirchSwinnertonDyer.Frobenius

/-!
# Dyadic arc masks
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.OddTest.Trial

open Stars P4 Raw SharedCat _root_.CategoryTheory CategoryTheory Limits

variable {C : Context} (T : Trial C)
open P2 Recovery Real Common

abbrev zone := Node.glob T.S

lemma hue : T.zone.Hue gaussChar := by
  refine ⟨gaussChar_isLocallyConstant, ?_⟩
  intro a b h
  let g : GalAbs ℚ →ₜ* ℤˣ := ⟨gaussChar,gaussChar_continuous⟩
  have k (v : FPlace ℚ) (hv : v.p ∉ (↑T.S : Set Nat.Primes)) :
      v.inertia ≤ g.ker :=
    fun _ => gaussChar_inertia v (fun e => hv (by
      have : v.p = ⟨2,Nat.prime_two⟩ := Subtype.ext e
      rw [this]
      exact T.two))
  exact congrArg (GalRam.lift g k) (Node.Agree.glob_iff.mp h)

def mask : ShardTint T.zone :=
  ⟨_, T.hue.map (· = 1)⟩

lemma mask_signed (g) (h : T.mask.ok g) : gaussChar g = 1 := h

lemma other_signed (g) (h : T.mask.other.ok g) : gaussChar g = -1 :=
  (Int.units_eq_one_or _).resolve_left h

section
variable (m : ShardTint T.zone) (e : T.E)

lemma road_leaf : e.a.val.Leaf e.lf.val := ⟨e.lf_mem, e.move⟩

abbrev shaded : T.E :=
  Road.ofPair _ _ e.ne ⟨_,(m.within (T.road_leaf e)).left⟩ e.face e.root

lemma shaded_u : (T.shaded m e).u = m.trim e.u := Aster.setWind_wind_self ..

lemma shaded_good (m : ShardTint T.zone) (e : T.E)
    (mood) (signed : ∀ g, m.ok g → gaussChar g = mood)
    (s : ShortWind (log 2) e.u) :
    (T.shaded m e).Good := by
  constructor
  · refine ⟨mood,fun g t hp => signed g ?_⟩
    by_contra h
    rw [T.shaded_u,m.trim_neg h] at hp
    exact lt_irrefl (0:ℝ) hp
  · rw [(T.shaded m e).valid.span_lt_iff _ (by positivity),T.shaded_u]
    exact s.of_le (m.trim_le _)

lemma shaded_mass : (T.shaded m e).u.mass + (T.shaded m.other e).u.mass = e.u.mass := by
  rw [← Spoke.mass_add (T.shaded m e).valid (T.shaded m.other e).valid,T.shaded_u,T.shaded_u]
  congr 1
  ext g t
  rcases m.trim_cases g e.u with ⟨a,b⟩|⟨a,b⟩ <;> simp [a,b]
end

lemma hefty (i j : T.I) (ne : i ≠ j) (b : ℝ) :
    ∃ e : T.E, e.Good ∧ b < e.u.mass := by
  have pos : 0 < log 2 := by positivity
  obtain ⟨w,hm,h⟩ := Window.exists_mass_large (half_pos pos) (2*b)
  have s : Span (log 2) w :=
    ⟨0,log 2/2,by linarith,fun _ t p => ⟨(h t p).1.le,(h t p).2.le⟩⟩
  let e : T.E := Road.ofPair i j ne (T.B.path i j s.short.plain) rfl rfl
  have big : 2*b < e.u.mass := by
    rwa [show e.u.mass = w.mass from Spoke.mass_uniform]
  have add := T.shaded_mass T.mask e
  by_cases hg : b < (T.shaded T.mask e).u.mass
  · exact ⟨_, T.shaded_good _ e _ T.mask_signed s,hg⟩
  · exact ⟨_, T.shaded_good _ e _ T.other_signed s,by linarith⟩

theorem roll_proof (i : T.I) :
    ∃ (j : T.I) (w : Spoke), w.Valid ∧ w ≠ 0 ∧
      ∀ x c, (w.shift x).height ≤ exp c →
        ∃ e : T.E, e.rt = i ∧ e.lf = j ∧ e.Good ∧ e.Deep T.D ∧ e.c = c ∧ e.u = w.shift x := by
  obtain ⟨j,ne,_⟩ := T.B.fresh i i
  obtain ⟨e,h,hm⟩ := T.hefty i j ne (T.D.width j)
  have nz := e.valid.mass_pos_iff.mp ((T.D.pos j).trans hm)
  refine ⟨j,e.u,e.valid,nz,fun x c hp => ?_⟩
  have k : (e.u.shift x).span < log 2 := (span_shift e.valid nz x).trans_lt h.span
  have f : Fine T.zone (e.u.shift x) := by
    constructor
    · exact (e.a.property.hue _).map (·.shift x)
    · have s := ((e.valid.shift x).span_lt_iff _ (by positivity)).mp k
      exact s.mono (Node.le_reach fun p _ => Node.log_two_le p)
  refine ⟨⟨i,j,ne,T.B.path i j f,rfl,rfl,c,hp⟩,rfl,rfl,⟨?_,k⟩,?_,rfl,rfl⟩
  · obtain ⟨a,ha⟩ := h.signed
    exact ⟨a,fun g t => ha g (t-x)⟩
  · exact planted_edge (different ne) ((Spoke.mass_shift e.valid x).symm ▸ hm)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.OddTest.Trial
