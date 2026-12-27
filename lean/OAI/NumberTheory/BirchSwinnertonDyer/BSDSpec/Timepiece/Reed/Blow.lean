module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Reed.Song
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Reed.Tuned.VanishingAPI
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump.Actor.Bounce

/-!
# Playing through prefix crops
-/

noncomputable section
@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Reed

open BSD BSD.P3
open _root_.CategoryTheory CategoryTheory Limits Filter Topology

open Common.Hodge P3.Timepiece

open SharedCat FM Jump
open scoped RankMetric
attribute [-simp] End.one_def End.mul_def

variable {C : Type 1} [SmallCategory C] [Abelian C] [Length C]
  {p : Nat.Primes} {X : C}
  {M : Type} {τ : Tuning} {L : Levels} {W : Windows p (len : C → ℝ) L}
  [Length.Complete C] {S : Stack (Cp p) M W} {i : L.Index} {A : Actor p (W.V i)}

namespace Stack.Laws
variable (s : S.Laws τ) (i : L.Index) (μ : M) (r : Bool)

def key : Console (Cp p) (End (W.V i)) (S.pitch μ) where
  stereo := S.stereo i μ
  good c := ‖c‖ = 1
  laws := s.stereo_laws i μ
  one := norm_one
  rev := r

lemma sound : Sounds S.keys i μ r (s.key i μ r) :=
  ⟨rfl,rfl,fun _ _ => rfl,fun _ _ _ => rfl⟩

lemma sized : (s.key i μ r).Sized := by
  intro I h
  rw [← (s.sound i μ r).H,mul_comm]
  exact s.elementary.size i μ r I h

end Stack.Laws

open Actor Phase

/-- Extend sharp playing to a marker via crops with rational
aperture. We ask for centeredness (commuting actions), and that
each crop has a play fitting below A. -/
lemma blow (h : Tuned τ S) (μ : M)
    (ce : ∀ r, A.Centered (h.laws.key i μ r))
    (sub : ∀ (r : Bool) (d : ℚ) (_ : 0 < d) (q : S.Crop τ μ r d),
      ∃ D, Sings q.smaller.keys i D μ ∧
        ∀ x, Links (q.f i) (D.eval x) (A.eval x)) :
    Sings S.keys i A μ := by
  suffices seed : ∀ r, A.Seed (h.laws.key i μ r) from
    fun r => ⟨_,_,h.laws.sound i μ r,(seed r).sharp (seed (!r))⟩
  intro r
  refine ⟨ce r,h.laws.sized i μ r,?_⟩
  intro I J hi hj j w x hw hs hl hr
  obtain ⟨d,lo,lt⟩ := exists_rat_btwn (show max I.snd J.snd < S.width μ from max_lt hi.2 hj.2)
  have si : In d I := ⟨hi.1.le, (le_max_left ..).trans lo.le⟩
  have sj : In d J := ⟨hj.1.le, (le_max_right ..).trans lo.le⟩
  have dpos := lt_of_lt_of_le (show 0 < I.fst from hi.1) si.fst_le
  obtain ⟨q⟩ := h.laws.crop μ r d dpos lt.le
  obtain ⟨D,s,link⟩ := sub r d (by exact_mod_cast dpos) q
  obtain ⟨u,c,g,a⟩ := s r

  have ev : ∀ᶠ y in 𝓝 x, Flight I J w (wave p j y) := by
    have cw : Continuous (wave p j) := by unfold wave; fun_prop
    have cw := cw.tendsto x
    filter_upwards [cw.eventually (le_mem_nhds hs),
      (cw.const_add _).eventually (le_mem_nhds hl),
      (cw.const_add _).eventually (ge_mem_nhds hr)] with _ hs hl hr
    exact ⟨hw,hs,hl,hr⟩
  refine ⟨_, ev, fun B _ hs y => ?_⟩
  have wd : q.smaller.keys.width μ = d := q.here
  have move := (a.leap (g.span.mp (wd.symm ▸ si)) (g.span.mp (wd.symm ▸ sj))
    (B:=B) (j:=j) (r:=w) (fun _ h => hs h) y).1

  have shift : Links (q.f i) (c.shift J) ((h.laws.key i μ r).shift J) := by
    rw [Console.shift,← g.taylor, links_square]
    exact q.taylor i J 1 ⟨sj, norm_one.le, .inr norm_one⟩
  have time : Links (q.f i) (D.time B) (A.time B) := link (.inl B)
  have twist b : Links (q.f i) (D.twist j b) (A.twist j b) := link (.inr _)

  intro f hf
  obtain ⟨ht,hf⟩ := FM.mem_inf.mp hf
  have sound := h.laws.sound i μ r
  rw [← sound.H, ← q.band i I si, g.H, mem_push] at hf
  obtain ⟨f,hb,rfl⟩ := hf
  have : f ∈ D.space B := by
    have := q.mono i
    rw [mem_space]
    apply injective_ap (q.f i)
    rw [time, mem_space.mp ht]
  rw [← shift.sub (twist y)]
  obtain ⟨v,hv,z,hz,e⟩ := FM.mem_sup.mp (move (FM.mem_inf.mpr ⟨this,hb⟩))
  rw [← e, map_add, FM.mem_sup]
  refine ⟨_,?_,_,(twist _).reach_mem hz,rfl⟩
  rw [← sound.jet]
  refine mem_of_le (q.van i r _ w (AInf.θ y).property) ?_
  rw [g.jet,mem_push]
  exact ⟨_,hv,rfl⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Reed
