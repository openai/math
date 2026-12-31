module

public import OAI.NumberTheory.Langlands.BlochKato.SW.Post

/-!
# Tuning

Achieve any strict nonzero attenuation. Also for a relay pair,
scaling together.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SW

open _root_.MeasureTheory Filter
open scoped Classical Topology
open Test
open Post

abbrev Level (w : ℝ) := Set.Ioc 0 w

lemma level_full {w : ℝ} (p : 0 < w) : w ∈ Level w := ⟨p,le_rfl⟩

lemma tune {w r a : ℝ} (p : 0 < w) (c : CanTune a (w*r)) :
    ∃ u ∈ Level w, u * r = a := by
  refine ⟨a/r,?_⟩
  rcases c with ⟨h,l⟩ | ⟨h,l⟩
  · have rp := pos_of_mul_pos_right (h.trans_le l) p.le
    exact ⟨⟨div_pos h rp, (div_le_iff₀ rp).mpr l⟩, div_mul_cancel₀ _ rp.ne'⟩
  · have rn : r < 0 := by
      by_contra! r
      exact (mul_nonneg p.le r).not_gt (l.trans_lt h)
    exact ⟨⟨div_pos_of_neg_of_neg h rn, (div_le_iff_of_neg rn).mpr l⟩, div_mul_cancel₀ _ rn.ne⟩

lemma fuse_scale (u v c) : fuse (u*c) (v*c) = fuse u v * c := by
  simp [fuse,← mul_add]

lemma tune_fuse {w h r a : ℝ} (p : 0 < w) (q : 0 < h) (c : CanTune a (r * fuse w h)) :
    ∃ u ∈ Level w, ∃ v ∈ Level h, r * fuse u v = a := by
  rw [mul_comm, ← one_mul (_ * r)] at c
  obtain ⟨z,⟨zp,zb⟩,e⟩ := tune zero_lt_one c
  refine ⟨w*z,⟨mul_pos p zp,mul_le_of_le_one_right p.le zb⟩,
    h*z,⟨mul_pos q zp,mul_le_of_le_one_right q.le zb⟩,?_⟩
  rw [fuse_scale,← e]
  ring

def Fork.level (f : Fork) (i : Bool) := if i then f.N else f.M

lemma Fork.target_z (f : Fork) (i) : f.D i = f.z i * f.level i := by cases i <;> rfl

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {n : ℕ} {B : Movie K n 1} {T : Type} {H : Hall B T} {W : Wave B} {L : Leak H W}
  {p : B.C.split} {w : W.Dot p} {b c : Badge H} {i j : Bool} {k l : ℤ} {S U : ℝ}
variable {f : Fork}

lemma Rail.beam_ne (x : Rail p w b i k S) (y : Pole p w c j) :
    b.beam ≠ c.beam := by
  rw [x.beam,y.beam]
  cases j <;> simp [axisBeam]

lemma Rail.ne (x : Rail p w b i k S) (h : H.Sound) (y : Pole p w c j) :
    b.index ≠ c.index :=
  x.present.ne h y.present (x.beam_ne y)

lemma Rail.separate (x : Rail p w b i k S) (h : H.Sound) (y : Rail p w c j l U) (n : k ≠ l) :
    b.index ≠ c.index :=
  x.present.ne h y.present (by rw [x.beam,y.beam]; exact fun e => n (Beam.leg.inj e))

/-- First or stop intensity factor equals oriented radius. -/
structure Up (p : B.C.split) (w : W.Dot p) (f : Fork) (i : Bool) (b : Badge H) : Prop where
  present : b.Present w
  factor : b.factor f (f.z i) = f.z i

lemma Pole.up (y : Pole p w b j) (f : Fork) (i) (e : f.low = j) :
    Up p w f i b :=
  ⟨y.present,(y.factor (f.z_pos _)).trans (ite_eq_left e)⟩

lemma Rail.up (x : Rail p w b j k S) (f : Fork) (i) (e : f.low = j) (d : f.z i ≤ S) :
    Up p w f i b :=
  ⟨x.present, by rw [x.factor (f.z_pos _),ite_eq_left e,min_eq_left d]⟩

namespace Up

variable (g : Up p w f i b)
include g

lemma gap_eq : gap f b i = f.z i * (f.level i - b.τ) := by
  rw [gap,f.target_z,g.factor,mul_sub]

lemma rate :
    b.weight * gap f b i = f.z i * b.weight * (f.level i - b.τ) := by
  rw [g.gap_eq]; ring

variable [NeZero n] {D z a : ℝ}

lemma full (h : H.Sound) (l : L.Nice)
    (hz : D * z ≤ f.z i * b.weight * (f.level i - b.τ)) :
    Pays (p:=p) L w f ⟨b,1,i,b.weight⟩ (D * (z * tr (b.d L w)))
      (f.z i * b.weight * (f.level i - b.τ)) :=
  pays_one p l g.present (level_full (b.weight_pos h)) g.rate
    (by rwa [g.factor,mul_div_cancel_right₀ _ (f.z_pos _).ne'])

lemma play (h : H.Sound) (l : L.Nice) (hz : D * z ≤ a)
    (c : CanTune a (f.z i * b.weight * (f.level i - b.τ))) :
    ∃ u, Pays (p:=p) L w f ⟨b,1,i,u⟩ (D * (z * tr (b.d L w))) a := by
  rw [← g.rate] at c
  obtain ⟨u,s,r⟩ := tune (b.weight_pos h) c
  exact ⟨u,pays_one p l g.present s r
    (by rwa [g.factor,mul_div_cancel_right₀ _ (f.z_pos _).ne'])⟩

end Up

lemma silent_echo [NeZero n] (x : Rail p w b i k S) (y : Pole p w c i)
    (e : f.low = i) (room : f.y < S) (tb : b.τ = f.N) (tc : c.τ = f.N)
    (h : H.Sound) (L : Leak H W) {key : Key W p}
    (kb : Cleared p w b key) (kc : Cleared p w c key)
    {a} (r : CanTune a
      (f.s * relay b.temp c.temp * (f.M - f.N) / (1 - f.s / f.y))) :
    ∃ u v, Pays (p:=p) L w f ⟨b,key,true,u⟩ 0 0 ∧ Pays (p:=p) L w f ⟨c,key,true,v⟩ 0 0 ∧
      Echo (p:=p) f ⟨b,key,true,u⟩ ⟨c,key,true,v⟩ a := by
  have q : CanTune a (f.δ * fuse b.weight c.weight) := by
    change CanTune _ (_ * relay b.temp c.temp)
    unfold Fork.δ
    convert r using 1
    ring
  obtain ⟨u,s,v,t,m⟩ := tune_fuse (b.weight_pos h) (c.weight_pos h) q
  refine ⟨u,v,silent kb s ?_,silent kc t ?_,rfl,rfl,x.tandem y e room,m⟩
  · rw [(x.up f true e room.le).gap_eq,tb,Fork.level]; simp
  · rw [(y.up f true e).gap_eq,tc,Fork.level]; simp

end OAI.NumberTheory.Langlands.BlochKato.SW
