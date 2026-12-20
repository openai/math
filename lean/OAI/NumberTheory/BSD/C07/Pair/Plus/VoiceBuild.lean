module

public import OAI.NumberTheory.BSD.C07.Pair.Plus.VoiceValid
public import OAI.NumberTheory.BSD.C06.Lex.Width

public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage
open OAI.NumberTheory.RankCircuits.EC (Geo)

namespace OAI.NumberTheory.BSD

namespace LexMod

variable {C : Stage} {E : Geo} {J : Scope} (F : LexMod (widthChart E J) C)

@[expose] def voice (z : Axis) : C07.Voice (fun d => F.eval (z.w d)) where
  op _ _ := F.act _ _

@[expose] def duet (x z : Axis) : C07.Duet (fun d e => F.eval (x.w d + z.w e)) where
  a _ := { op := fun _ _ => F.act _ _ }
  b _ := { op := fun _ _ => F.act _ _ }

end LexMod

namespace C07

namespace Voice

variable {C : Stage} {X : ℚ → C.Obj}
variable (v : Voice X) (E : Geo) (K : C.Scalars Kalg) (z : Axis) (p : Set ℚ)

structure Score (F : LexMod (widthChart E {z}) C)
    (f : ∀ d, F.eval (z.w d) ⟶ₒ X d) : Prop where
  linear : F.IsLinear K
  good {d} (hd : d ∈ p) : F.Good (z.w d)
  inter : (F.voice z).Intertwines v E z p f
  bij {d} (hd : d ∈ p) : Function.Bijective (f d)

def build : LexMod (widthChart E {z}) C :=
  Classical.epsilon (fun F => ∃ f, v.Score E K z p F f)

def buildMap : ∀ d, (v.build E K z p).eval (z.w d) ⟶ₒ X d :=
  Classical.epsilon (v.Score E K z p (v.build E K z p))

variable {v E K z p}

theorem build_spec (h : ∃ F f, v.Score E K z p F f) :
    v.Score E K z p (v.build E K z p) (v.buildMap E K z p) :=
  Classical.epsilon_spec (Classical.epsilon_spec h)

/-- Detection of morphisms on the specified tail. -/
structure Detector (z : Axis) (p : Set ℚ) : Prop where
  lift {C : Stage} {E : Geo} {F G : LexMod (widthChart E {z}) C}
    {f : ∀ d, F.eval (z.w d) ⟶ₒ G.eval (z.w d)}
    (h : (F.voice z).Intertwines (G.voice z) E z p f) :
    ∃ t : F.Hom G, ∀ d ∈ p, t.eval (z.w d) = f d
  ext {C : Stage} {E : Geo} {F G : LexMod (widthChart E {z}) C}
    {t t' : F.Hom G}
    (h : ∀ d ∈ p, t.eval (z.w d) = t'.eval (z.w d)) :
    t = t'
  iso {C : Stage} {E : Geo} {F G : LexMod (widthChart E {z}) C}
    {f : ∀ d, F.eval (z.w d) ⟶ₒ G.eval (z.w d)}
    (h : (F.voice z).Intertwines (G.voice z) E z p f)
    (hf : ∀ d ∈ p, Function.Bijective (f d)) :
    ∃ t : F.Iso G, ∀ d ∈ p, t.hom.eval (z.w d) = f d

end Voice

namespace Duet

variable {C : Stage} {X : ℚ → ℚ → C.Obj}
variable (v : Duet X) (E : Geo) (K : C.Scalars Kalg) (x z : Axis) (p q : Set ℚ)

structure Score (F : LexMod (widthChart E {x,z}) C)
    (f : ∀ d e, F.eval (x.w d + z.w e) ⟶ₒ X d e) : Prop where
  linear : F.IsLinear K
  good {d e} (hd : d ∈ p) (he : e ∈ q) : F.Good (x.w d + z.w e)
  inter : (F.duet x z).Intertwines v E x z p q f
  bij {d e} (hd : d ∈ p) (he : e ∈ q) : Function.Bijective (f d e)

def build : LexMod (widthChart E {x,z}) C :=
  Classical.epsilon (fun F => ∃ f, v.Score E K x z p q F f)

def buildMap : ∀ d e, (v.build E K x z p q).eval (x.w d + z.w e) ⟶ₒ X d e :=
  Classical.epsilon (v.Score E K x z p q (v.build E K x z p q))

variable {v E K x z p q}

theorem build_spec (h : ∃ F f, v.Score E K x z p q F f) :
    v.Score E K x z p q (v.build E K x z p q) (v.buildMap E K x z p q) :=
  Classical.epsilon_spec (Classical.epsilon_spec h)

/-- Detection of morphisms on the specified tail. -/
structure Detector (x z : Axis) (p q : Set ℚ) : Prop where
  lift {C : Stage} {E : Geo} {F G : LexMod (widthChart E {x,z}) C}
    {f : ∀ d e, F.eval (x.w d + z.w e) ⟶ₒ G.eval (x.w d + z.w e)}
    (h : (F.duet x z).Intertwines (G.duet x z) E x z p q f) :
    ∃ t : F.Hom G, ∀ d ∈ p, ∀ e ∈ q, t.eval (x.w d + z.w e) = f d e
  ext {C : Stage} {E : Geo} {F G : LexMod (widthChart E {x,z}) C}
    {t t' : F.Hom G}
    (h : ∀ d ∈ p, ∀ e ∈ q, t.eval (x.w d + z.w e) = t'.eval (x.w d + z.w e)) :
    t = t'
  iso {C : Stage} {E : Geo} {F G : LexMod (widthChart E {x,z}) C}
    {f : ∀ d e, F.eval (x.w d + z.w e) ⟶ₒ G.eval (x.w d + z.w e)}
    (h : (F.duet x z).Intertwines (G.duet x z) E x z p q f)
    (hf : ∀ d ∈ p, ∀ e ∈ q, Function.Bijective (f d e)) :
    ∃ t : F.Iso G, ∀ d ∈ p, ∀ e ∈ q, t.hom.eval (x.w d + z.w e) = f d e

end Duet

class VoiceBuildAPI : Prop where
  voice_build {C : Stage} {E : Geo} {K : C.Scalars Kalg}
      {z : Axis} {p : Set ℚ} {X : ℚ → C.Obj} {v : Voice X}
      (hv : v.Valid E K z p) :
    v.Score E K z p (v.build E K z p) (v.buildMap E K z p)
  valid_voice {C : Stage} {E : Geo} {K : C.Scalars Kalg}
      {J : Scope} {F : LexMod (widthChart E J) C} (h : F.IsLinear K)
      {z : Axis} (hz : z ∈ J) (hz' : z.div)
      {p : Set ℚ} (pn : p.Nonempty) (pu : IsUpperSet p)
      (hg : ∀ d ∈ p, F.Good (z.w d)) :
    (F.voice z).Valid E K z p
  voice_detector {z : Axis} (hz' : z.div)
      {p : Set ℚ} (pn : p.Nonempty) (pu : IsUpperSet p) :
    Voice.Detector z p

  duet_build {C : Stage} {E : Geo} {K : C.Scalars Kalg}
      {x z : Axis} {p q : Set ℚ} {X : ℚ → ℚ → C.Obj} {v : Duet X}
      (hv : v.Valid E K x z p q) (hne : x ≠ z) :
    v.Score E K x z p q (v.build E K x z p q) (v.buildMap E K x z p q)
  valid_duet {C : Stage} {E : Geo} {K : C.Scalars Kalg}
      {J : Scope} {F : LexMod (widthChart E J) C} (h : F.IsLinear K)
      {x z : Axis} (hx : x ∈ J) (hz : z ∈ J) (hx' : x.div) (hz' : z.div)
      {p q : Set ℚ} (pn : p.Nonempty) (pu : IsUpperSet p)
      (qn : q.Nonempty) (qu : IsUpperSet q)
      (hg : ∀ d ∈ p, ∀ e ∈ q, F.Good (x.w d + z.w e)) :
    (F.duet x z).Valid E K x z p q
  duet_detector {x z : Axis} (hx' : x.div) (hz' : z.div) (hne : x ≠ z)
      {p q : Set ℚ} (pn : p.Nonempty) (pu : IsUpperSet p)
      (qn : q.Nonempty) (qu : IsUpperSet q) :
    Duet.Detector x z p q

  pencil {C : Stage} {E : Geo} {K : C.Scalars Kalg}
      {z : Axis} {p : Set ℚ} {X : ℚ → C.Obj} {v : Voice X}
      (hv : v.Valid E K z p) {a b c : ℚ} (ha : a ∈ p) (hb : b ∈ p) (hc : c ∈ p)
      (he : b - a = c - b) {s t : MarkVal}
      (hs : s ∈ marks E (z.w (b-a))) (ht : t ∈ marks E (z.w (b-a)))
      (hst : IsCoprime s t) :
    v.Pencil s t a b c

alias Voice.Valid.pencil := VoiceBuildAPI.pencil

alias Voice.Valid.score := VoiceBuildAPI.voice_build
alias _root_.OAI.NumberTheory.BSD.LexMod.IsLinear.valid_voice := VoiceBuildAPI.valid_voice
alias Voice.detector := VoiceBuildAPI.voice_detector

namespace Voice

variable {C : Stage} {E : Geo} {K : C.Scalars Kalg}
variable {X : ℚ → C.Obj} {v : Voice X} {z : Axis} {p : Set ℚ}
variable [VoiceBuildAPI] (hv : v.Valid E K z p)

include hv

theorem Valid.build_linear : (v.build E K z p).IsLinear K :=
  (hv.score).linear

theorem Valid.build_good {d} (hd : d ∈ p) :
    (v.build E K z p).Good (z.w d) :=
  (hv.score).good hd

@[expose] def Valid.buildIso {d} (hd : d ∈ p) :
    (v.build E K z p).eval (z.w d) ≅ₒ X d :=
  ⟨_, (hv.score).bij hd⟩

theorem Valid.buildIso_hom {d} (hd : d ∈ p) :
    (hv.buildIso hd).hom = v.buildMap E K z p d :=
  rfl

theorem Valid.detector : Detector z p :=
  Voice.detector hv.div hv.nonempty hv.upper

end Voice


alias Duet.Valid.score := VoiceBuildAPI.duet_build
alias _root_.OAI.NumberTheory.BSD.LexMod.IsLinear.valid_duet := VoiceBuildAPI.valid_duet
alias Duet.detector := VoiceBuildAPI.duet_detector

namespace Duet

variable {C : Stage} {E : Geo} {K : C.Scalars Kalg}
variable {X : ℚ → ℚ → C.Obj} {v : Duet X} {x z : Axis} {p q : Set ℚ}
variable [VoiceBuildAPI] (hv : v.Valid E K x z p q) (hne : x ≠ z)

include hv hne

theorem Valid.build_linear : (v.build E K x z p q).IsLinear K :=
  (hv.score hne).linear

theorem Valid.build_good {d e} (hd : d ∈ p) (he : e ∈ q) :
    (v.build E K x z p q).Good (x.w d + z.w e) :=
  (hv.score hne).good hd he

@[expose] def Valid.buildIso {d e} (hd : d ∈ p) (he : e ∈ q) :
    (v.build E K x z p q).eval (x.w d + z.w e) ≅ₒ X d e :=
  ⟨_, (hv.score hne).bij hd he⟩

theorem Valid.buildIso_hom {d e} (hd : d ∈ p) (he : e ∈ q) :
    (hv.buildIso hne hd he).hom = v.buildMap E K x z p q d e :=
  rfl

theorem Valid.detector : Detector x z p q :=
  Duet.detector hv.x_div hv.z_div hne hv.pne hv.pup hv.qne hv.qup

end Duet

end C07
end OAI.NumberTheory.BSD
