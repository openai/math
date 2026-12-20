module

public import OAI.NumberTheory.BSD.C07.Pair.Plus.VoiceBuild
public import OAI.NumberTheory.BSD.C07.Pair.Plus.Chorus
public import OAI.NumberTheory.BSD.C06.Lex.WidthAct
import OAI.NumberTheory.BSD.C06.Lex.WidthLinear
import OAI.NumberTheory.BSD.C07.Pair.Plus.DiagGrid
import OAI.NumberTheory.BSD.Cat.ExactIso

/-!
# Specialization to one and two axes

Proof of `VoiceBuildAPI`. Use direct marker laws for the Voice and
Duet induced by LexMod. Use the Chorus theorem for building and
detection. After building, retrieve the other pencil laws.
-/

-- Speed synthesis
attribute [-instance] IntermediateField.instModuleSubtypeMem
  IntermediateField.instSMulSubtypeMem Subsemiring.instModuleSubtypeMem

noncomputable section
open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage OAI.NumberTheory.ShaFiniteness.Stage.Obj
open OAI.NumberTheory.RankCircuits.EC (Geo)

namespace OAI.NumberTheory.BSD.C07

variable {C : Stage} {E : Geo} {J : Scope} {K : C.Scalars Kalg}
variable {F G : LexMod (widthChart E J) C}
variable {x z : Axis} {p q : Set ℚ}

open AG

section Laws

variable [EncodeAPI] [stage.GradeAPI] [MarkAPI]

def lineVoice (F : LexMod (widthChart E J) C) (w : ℚ → Width) :
    Voice (fun d => F.eval (w d)) :=
  ⟨fun _ _ => F.act _ _⟩

theorem valid_line (h : F.IsLinear K) (hz : z ∈ J) (dz : z.div)
    (w : ℚ → Width) (e : ∀ a b, w b - w a = z.w (b-a))
    (pn : p.Nonempty) (pu : IsUpperSet p)
    (g : ∀ d ∈ p, F.Good (w d)) :
    (lineVoice F w).Valid E K z p where
  div := dz
  nonempty := pn
  upper := pu
  one _ := F.act_one _
  add _ _ _ _ := F.act_add ..
  smul _ _ _ _ := h.act_smul ..
  mul ha hb hc ht hs :=
    F.act_mul (g _ ha).valid (g _ hb).valid (g _ hc).valid (by rwa [e]) (by rwa [e])
  basic {a} ha := by
    have step r : w (r+2) = w r + 2 • z.sq := by
      rw [← sub_eq_iff_eq_add', e, add_sub_cancel_left, Axis.w_two]
    simp only [Voice.Pencil, lineVoice]
    rw [← F.act_neg, step (a+2), step a]
    exact (g a ha).short_step hz

theorem valid_duet (h : F.IsLinear K)
    (hx : x ∈ J) (hz : z ∈ J) (dx : x.div) (dz : z.div)
    (pn : p.Nonempty) (pu : IsUpperSet p) (qn : q.Nonempty) (qu : IsUpperSet q)
    (hg : ∀ d ∈ p, ∀ e ∈ q, F.Good (x.w d + z.w e)) :
    (F.duet x z).Valid E K x z p q := by
  have a d d' e : x.w d' + z.w e - (x.w d + z.w e) = x.w (d'-d) := by
    rw [add_sub_add_right_eq_sub, Axis.w_sub]
  have b d e e' : x.w d + z.w e' - (x.w d + z.w e) = z.w (e'-e) := by
    rw [add_sub_add_left_eq_sub, Axis.w_sub]
  refine ⟨pn, qn,
    fun {e} he => valid_line h hx dx _ (fun d d' => a d d' e) pn pu (fun d hd => hg d hd e he),
    fun {d} hd => valid_line h hz dz _ (b d) qn qu (hg d hd), ?_⟩
  intro d d' e e' s t hd hd' he he' hs ht
  have v := (hg d hd e he).valid
  have v' := (hg d' hd' e' he').valid
  calc
    _ = F.act _ _ (s*t) :=
      (F.act_mul v (hg d hd e' he').valid v' (by rwa [a]) (by rwa [b])).symm
    _ = F.act _ _ (t*s) := by rw [mul_comm]
    _ = _ :=
      F.act_mul v (hg d' hd' e he).valid v' (by rwa [b]) (by rwa [a])

omit [MarkAPI] in
theorem Voice.Score.pencil {X : ℚ → C.Obj} {v : Voice X} {F f}
    (h : v.Score E K z p F f) (dz : z.div)
    {a b c} (ha : a ∈ p) (hb : b ∈ p) (hc : c ∈ p)
    (he : b-a = c-b) {s t} (hs : s ∈ marks E (z.w (b-a))) (ht : t ∈ marks E (z.w (b-a)))
    (hst : IsCoprime s t) :
    v.Pencil s t a b c := by
  have u : (F.voice z).Pencil s t a b c := by
    have nz : GoodWidthIn {z} (z.w (b-a)) := .w (by simp) dz
    have short := (h.good ha).short_pencil nz nz hs ht (.of_isCoprime hst)
    have e (a b) : z.w a + z.w (b-a) = z.w b := by
      rw [← Axis.w_add, add_sub_cancel]
    rw [F.act_neg, e, he, e] at short
    exact short
  let i d (hd : d ∈ p) : F.eval (z.w d) ≅ₒ X d := ⟨_, h.bij hd⟩
  unfold Voice.Pencil at u ⊢
  refine u.transport (i _ ha) ((i _ hb).prod (i _ hb)) (i _ hc) ?_ ?_
  · exact Hom.ext (fun x => Prod.ext
      (DFunLike.congr_fun (h.inter ha hb hs) x)
      (DFunLike.congr_fun (h.inter ha hb ht) x))
  · refine Hom.ext (fun x => ?_)
    change f c (-((F.voice z).op b c t x.1) + (F.voice z).op b c s x.2) = _
    rw [map_add, map_neg, ← Obj.Hom.comp_apply, ← Obj.Hom.comp_apply (f c) _ x.2]
    rw [he] at hs ht
    rw [h.inter hb hc ht, h.inter hb hc hs]
    rfl

end Laws

namespace Voice

abbrev iz (z : Axis) : ({z} : Scope) := ⟨z, by simp⟩
theorem one_axis (i : ({z} : Scope)) : i = (iz z) := Subsingleton.elim _ _

abbrev dom (z : Axis) (p : Set ℚ) : Set (({z} : Scope) → ℚ) :=
  {a | a (iz z) ∈ p}

theorem domain (dz : z.div) (pn : p.Nonempty) (pu : IsUpperSet p) :
    AllDiv ({z} : Scope) ∧ (dom z p).Nonempty ∧ IsUpperSet (dom z p) := by
  obtain ⟨a,ha⟩ := pn
  exact ⟨by simpa [AllDiv], ⟨fun _ => a, ha⟩, fun _ _ h => pu (h (iz z))⟩

theorem score [ChorusAPI] {X : ℚ → C.Obj} {v : Voice X} (h : v.Valid E K z p) :
    v.Score E K z p (v.build E K z p) (v.buildMap E K z p) := by
  obtain ⟨hd,hn,hu⟩ := domain h.div h.nonempty h.upper
  let V : Chorus (fun d : ({z} : Scope) → ℚ => X (d (iz z))) := ⟨fun _ _ _ => v.op _ _⟩
  have H : V.Valid E K (dom z p) := by
    refine ⟨hd,hn,hu,fun _ _ ha => h.one ha,?_,?_,?_,?_,?_⟩
    all_goals intro i; have := one_axis i; subst i
    · exact fun _ _ ha hb _ _ _ hs ht => h.add ha hb hs ht
    · exact fun _ _ ha hb _ r _ hs => h.smul ha hb r hs
    · exact fun _ _ _ ha hb hc _ _ _ _ ht hs => h.mul ha hb hc ht hs
    · intro a b c ha _ _ _ _ eb ec
      change v.Pencil _ _ (a (iz z)) (b (iz z)) (c (iz z))
      rw [ec, eb]
      exact h.basic ha
    · intro j ne
      exact (ne (one_axis j).symm).elim
  obtain ⟨F,f,hF,hg,hb,hc⟩ := Chorus.realize_weight diagW_singleton H
  refine build_spec ⟨F, fun d => f (fun _ => d), hF,
    fun {d} ha => hg (fun _ => d) ha, ?_, fun ha => hb _ ha⟩
  intro a ha b h' s hs
  exact hc (fun _ => a) ha (fun _ => b) h' (iz z)
    (fun j ne => (ne (one_axis j)).elim) s hs

theorem go {F G : LexMod (widthChart E ({z} : Scope)) C}
    {f : ∀ d, F.eval (z.w d) ⟶ₒ G.eval (z.w d)}
    (D : Chorus.Detector (dom z p))
    (hf : (F.voice z).Intertwines (G.voice z) E z p f) :
    (∃ g : F.Hom G, ∀ d ∈ p, g.eval (z.w d) = f d) ∧
    ((∀ d ∈ p, Function.Bijective (f d)) →
      ∃ g : F.Iso G, ∀ d ∈ p, g.hom.eval (z.w d) = f d) := by
  obtain ⟨⟨g,e⟩,e'⟩ := D.extend_weight (by simp) diagW_singleton (fun d => f (d (iz z)))
    (by intro a ha b hb i; have := one_axis i; subst i; exact fun _ _ hs => hf ha hb hs)
  refine ⟨⟨g, fun d => e (fun _ => d)⟩, fun hb => ?_⟩
  obtain ⟨u,eu⟩ := e' (fun _ h => hb _ h)
  exact ⟨u, fun d => eu (fun _ => d)⟩

theorem detection [ChorusAPI] (dz : z.div) (pn : p.Nonempty) (pu : IsUpperSet p) :
    Detector z p := by
  obtain ⟨hd,hn,hu⟩ := domain dz pn pu
  have D := Chorus.detector hd hn hu
  refine ⟨fun h => (go D h).1, fun e => D.ext ?_, fun h => (go D h).2⟩
  intro d h
  rw [diagW_singleton]
  exact e _ h

end Voice

namespace Duet

/-! ## Two axes

A diagonal d reads as coordinates (d ix, d iz).
-/

abbrev pair (x z : Axis) : Scope := {x,z}
abbrev ix : pair x z := ⟨x, Finset.mem_insert_self ..⟩
abbrev iz : pair x z := ⟨z, by simp [pair]⟩
abbrev wt (a : pair x z → ℚ) := x.w (a ix) + z.w (a iz)
abbrev dom (x z : Axis) (p q : Set ℚ) : Set (pair x z → ℚ) :=
  {a | a ix ∈ p ∧ a iz ∈ q}

theorem axes (i : pair x z) : i = ix ∨ i = iz := by
  have h := i.property
  simp only [pair, Finset.mem_insert, Finset.mem_singleton] at h
  exact h.imp Subtype.ext Subtype.ext

variable (ne : x ≠ z)

include ne

theorem wt_eq (a : pair x z → ℚ) : diagW a = wt a :=
  diagW_pair ne a

theorem diff : (ix : pair x z) ≠ iz :=
  fun e => ne (congrArg Subtype.val e)

theorem pair_surj (d e : ℚ) :
    ∃ a : pair x z → ℚ, d = a ix ∧ e = a iz :=
  ⟨fun i => if i = ix then d else e, by simp, by simp only [ite_eq_right (diff ne).symm]⟩

theorem domain (dx : x.div) (dz : z.div)
    (pn : p.Nonempty) (pu : IsUpperSet p) (qn : q.Nonempty) (qu : IsUpperSet q) :
    AllDiv (pair x z) ∧ (dom x z p q).Nonempty ∧ IsUpperSet (dom x z p q) := by
  obtain ⟨d,hd⟩ := pn
  obtain ⟨e,he⟩ := qn
  obtain ⟨a,rfl,rfl⟩ := pair_surj ne d e
  exact ⟨by simp [AllDiv, pair, dx, dz], ⟨a, hd, he⟩,
    fun _ _ h g => ⟨pu (h ix) g.1, qu (h iz) g.2⟩⟩

section Build

variable {X : ℚ → ℚ → C.Obj} {v : Duet X}

def op (v : Duet X) (i : pair x z) (d e d' e' : ℚ) (s : MarkVal) :
    X d e ⟶ₒ X d' e' :=
  if i = ix then
    if h : e=e' then h ▸ (v.a e).op d d' s else 0
  else if h : d=d' then h ▸ (v.b d).op e e' s else 0

omit ne in
theorem op_x (v : Duet X) (d e d' s) :
    v.op (ix : pair x z) d e d' e s = (v.a e).op d d' s := by
  simp [op]

theorem op_z (v : Duet X) (d e e' s) :
    v.op (iz : pair x z) d e d e' s = (v.b d).op e e' s := by
  simp [op, (diff ne).symm]

def cho (v : Duet X) (x z : Axis) :
    Chorus (fun a : pair x z → ℚ => X (a ix) (a iz)) :=
  ⟨fun i _ _ => v.op i _ _ _ _⟩

theorem valid (h : v.Valid E K x z p q) :
    (v.cho x z).Valid E K (dom x z p q) := by
  obtain ⟨hd,hn,hu⟩ := domain ne h.x_div h.z_div h.pne h.pup h.qne h.qup
  have ex := diff ne
  have ez := ex.symm
  refine ⟨hd,hn,hu,?_,?_,?_,?_,?_,?_⟩
  · intro i a ha
    dsimp only [cho]
    rcases axes i with rfl|rfl
    · rw [op_x]
      exact (h.a ha.2).one ha.1
    · rw [op_z ne]
      exact (h.b ha.1).one ha.2
  · intro i a b ha hb ab s t hs ht
    dsimp +instances only [cho]
    rcases axes i with rfl|rfl
    · rw [← ab iz ez, op_x, op_x, op_x]
      exact (h.a ha.2).add ha.1 hb.1 hs ht
    · rw [← ab ix ex, op_z ne, op_z ne, op_z ne]
      exact (h.b ha.1).add ha.2 hb.2 hs ht
  · intro i a b ha hb ab r s hs
    dsimp only [cho]
    rcases axes i with rfl|rfl
    · rw [← ab iz ez, op_x, op_x]
      exact (h.a ha.2).smul ha.1 hb.1 r hs
    · rw [← ab ix ex, op_z ne, op_z ne]
      exact (h.b ha.1).smul ha.2 hb.2 r hs
  · intro i a b c ha hb hc ab bc s t ht hs
    dsimp only [cho]
    rcases axes i with rfl|rfl
    · rw [← bc iz ez, ← ab iz ez, op_x, op_x, op_x]
      exact (h.a ha.2).mul ha.1 hb.1 hc.1 ht hs
    · rw [← bc ix ex, ← ab ix ex, op_z ne, op_z ne, op_z ne]
      exact (h.b ha.1).mul ha.2 hb.2 hc.2 ht hs
  · intro i a b c ha _ _ ab bc eb ec
    dsimp +instances only [Chorus.Pencil, cho]
    rcases axes i with rfl|rfl
    · rw [← bc iz ez, ← ab iz ez, ec, eb]
      simp only [op_x]
      exact (h.a ha.2).basic ha.1
    · rw [← bc ix ex, ← ab ix ex, ec, eb]
      simp only [op_z ne]
      exact (h.b ha.1).basic ha.2
  · intro i j hne a b c d ha hb hc _ ab ac bd cd s t hs ht
    dsimp only [cho]
    rcases axes i with rfl|rfl <;> rcases axes j with rfl|rfl
    · exact (hne rfl).elim
    · rw [← ab iz ez, ← ac ix ex, ← bd ix ex, ← cd iz ez,
        op_x, op_z ne, op_z ne, op_x]
      exact h.comm ha.1 hb.1 ha.2 hc.2 hs ht
    · rw [← ab ix ex, ← ac iz ez, ← bd iz ez, ← cd ix ex,
        op_z ne, op_x, op_x, op_z ne]
      exact (h.comm ha.1 hc.1 ha.2 hb.2 ht hs).symm
    · exact (hne rfl).elim

theorem score [ChorusAPI] (h : v.Valid E K x z p q) :
    v.Score E K x z p q (v.build E K x z p q) (v.buildMap E K x z p q) := by
  obtain ⟨F,f,hF,hg,hb,hc⟩ := Chorus.realize_weight (wt_eq ne) (valid ne h)
  have inj : Function.Injective (fun a : pair x z → ℚ => (a ix, a iz)) := by
    intro a b e
    funext i
    rcases axes i with rfl|rfl
    · exact congrArg Prod.fst e
    · exact congrArg Prod.snd e
  obtain ⟨g,rfl⟩ := strictize inj
    (fun r => F.eval (x.w r.1 + z.w r.2) ⟶ₒ X r.1 r.2) (fun _ => 0) f
  dsimp only [wt, cho] at hc
  refine build_spec ⟨F, fun d e => g (d,e), hF, ?_, ⟨?_,?_⟩, ?_⟩
  · intro d e hd he
    obtain ⟨a,rfl,rfl⟩ := pair_surj ne d e
    exact hg a ⟨hd,he⟩
  · intro e he d hd d' hd' s hs
    obtain ⟨a,rfl,rfl⟩ := pair_surj ne d e
    obtain ⟨b,rfl,e⟩ := pair_surj ne d' (a iz)
    have step : AxisStep ix a b := by
      intro i hi
      rcases axes i with rfl|rfl
      · exact (hi rfl).elim
      · exact e
    have comm := hc a ⟨hd,he⟩ b ⟨hd',e ▸ he⟩ _ step s hs
    rw [← e, op_x] at comm
    exact comm
  · intro d hd e he e' he' s hs
    obtain ⟨a,rfl,rfl⟩ := pair_surj ne d e
    obtain ⟨b,e,rfl⟩ := pair_surj ne (a ix) e'
    have step : AxisStep iz a b := by
      intro i hi
      rcases axes i with rfl|rfl
      · exact e
      · exact (hi rfl).elim
    have comm := hc a ⟨hd,he⟩ b ⟨e ▸ hd,he'⟩ _ step s hs
    rw [← e, op_z ne] at comm
    exact comm
  · intro d e hd he
    obtain ⟨a,rfl,rfl⟩ := pair_surj ne d e
    exact hb a ⟨hd,he⟩

end Build

theorem go {F G : LexMod (widthChart E (pair x z)) C}
    {f : ∀ d e, F.eval (x.w d + z.w e) ⟶ₒ G.eval (x.w d + z.w e)}
    (D : Chorus.Detector (dom x z p q))
    (hf : (F.duet x z).Intertwines (G.duet x z) E x z p q f) :
    (∃ g : F.Hom G, ∀ d ∈ p, ∀ e ∈ q, g.eval (x.w d + z.w e) = f d e) ∧
    ((∀ d ∈ p, ∀ e ∈ q, Function.Bijective (f d e)) →
      ∃ g : F.Iso G, ∀ d ∈ p, ∀ e ∈ q, g.hom.eval (x.w d + z.w e) = f d e) := by
  obtain ⟨⟨g,hg⟩,hi⟩ := D.extend_weight (by simp [pair]) (wt_eq ne) (fun a => f (a ix) (a iz)) (by
    intro a ha b hb i ab s hs
    dsimp only [wt]
    rcases axes i with rfl|rfl
    · rw [← ab iz (diff ne).symm]
      exact hf.a ha.2 ha.1 hb.1 hs
    · rw [← ab ix (diff ne)]
      exact hf.b ha.1 ha.2 hb.2 hs)
  refine ⟨⟨g, ?_⟩, fun hb => ?_⟩
  · intro d hd e he
    obtain ⟨a,rfl,rfl⟩ := pair_surj ne d e
    exact hg a ⟨hd,he⟩
  obtain ⟨u,eu⟩ := hi (fun _ ha => hb _ ha.1 _ ha.2)
  refine ⟨u, fun d hd e he => ?_⟩
  obtain ⟨a,rfl,rfl⟩ := pair_surj ne d e
  exact eu a ⟨hd,he⟩

theorem detection [ChorusAPI] (dx : x.div) (dz : z.div)
    (pn : p.Nonempty) (pu : IsUpperSet p) (qn : q.Nonempty) (qu : IsUpperSet q) :
    Detector x z p q := by
  obtain ⟨hd,hn,hu⟩ := domain ne dx dz pn pu qn qu
  have D := Chorus.detector hd hn hu
  refine ⟨fun h => (go ne D h).1, fun e => D.ext ?_, fun h => (go ne D h).2⟩
  intro a ha
  rw [wt_eq ne]
  exact e _ ha.1 _ ha.2

end Duet

public theorem fillVoiceBuildAPI [ChorusAPI] [EncodeAPI] [stage.GradeAPI] [MarkAPI] :
    VoiceBuildAPI where
  voice_build := Voice.score
  duet_build h ne := Duet.score ne h
  valid_voice h _ hz dz _ pn pu hg :=
    valid_line h hz dz _ (fun a b => (Axis.w_sub _ b a).symm) pn pu hg
  valid_duet h _ _ hx hz dx dz _ _ pn pu qn qu hg := valid_duet h hx hz dx dz pn pu qn qu hg
  voice_detector dz _ pn pu := Voice.detection dz pn pu
  duet_detector dx dz ne _ _ pn pu qn qu := Duet.detection ne dx dz pn pu qn qu
  pencil h := (Voice.score h).pencil h.div

end OAI.NumberTheory.BSD.C07
