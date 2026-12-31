module

public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Stripe
import OAI.NumberTheory.Langlands.BlochKato.TP.LiftChain

/-! Reading bands through the boundary maps. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.FIN

open Function
open scoped DC

namespace Stripe

variable {R : Type} [Ring R] {X Y Z : Stripe R}

lemma proj_surjective (X : Stripe R) : Surjective X.proj.f :=
  X.i.range.ses.surj

namespace Sound
variable (h : X.Sound)
include h

lemma formula :
    X.send = (X.short h).δ 0 1 rfl ∘ₗ X.strip.mkH 0 := dite_eq_left h

lemma exact : Exact X.ink X.send := by
  rw [h.formula]
  intro z
  change (X.short h).δ 0 1 rfl (X.strip.mkH 0 z) = 0 ↔ _
  constructor
  · intro hz
    -- as in RC `DC.Short.ses_cycles`, spelling out the δ=0 premise
    obtain ⟨y,hy,e⟩ := (X.short h).surj z.2.1
    obtain ⟨x,hx,hf⟩ := (X.short h).lift (X.high.homog_d rfl hy)
      (by rw [← DC.Hom.d_f,e]; exact z.2.2)
    have cx := (X.short h).cycle hx (by rw [hf,DC.dd])
    have ez := (X.short h).δ_cls 0 1 rfl hx hy hf
    rw [e,DC.cls_val,hz] at ez
    obtain ⟨w,hw,he⟩ := X.low.exists_primitive 0 rfl hx cx ez.symm
    refine ⟨⟨y-X.i.f w, ?_⟩,Subtype.ext ?_⟩
    · rw [DC.mem_cycles]
      constructor
      · rw [map_sub,hy,X.i.homog hw]
      · rw [map_sub,DC.Hom.d_f,he,hf,sub_self]
    · change X.proj.f (y-X.i.f w) = _
      rw [map_sub,e,(X.short h).zero hw,sub_zero]

  · rintro ⟨a,rfl⟩
    exact ((X.short h).exact_H_δ 0 1 rfl _).mpr ⟨_, X.proj.H_mkH 0 a⟩

lemma exactH : Exact X.send (X.i.H 1) := by
  rw [h.formula]
  intro x
  rw [(X.short h).exact_δ_H 0 1 rfl]
  constructor
  · rintro ⟨y,rfl⟩
    obtain ⟨z,rfl⟩ := X.strip.mkH_surjective 0 y
    exact ⟨z,rfl⟩
  · rintro ⟨y,rfl⟩
    exact ⟨_,rfl⟩

lemma injective (cold : ∀ x : X.high.cycles 0, x=0) : Injective X.send := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨y,rfl⟩ := (h.exact x).mp hx
  rw [cold y,map_zero]

lemma front (cold : ∀ x : X.low.cycles 0, x=0) (hot : X.high.Van 1) : X.Front := by
  refine ⟨h, ?_, h.exact, fun x => (h.exactH x).mp (hot.elim ..)⟩
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨y,rfl⟩ := ((X.short h).exact_cycles 0 x).mp hx
  rw [cold y,map_zero]

end Sound

namespace Maps

variable {a : X.low ⟶d Y.low} {b : X.high ⟶d Y.high} (m : X.Maps Y a b)
include m

lemma value (x) : b.f (X.i.f x) = Y.i.f (a.f x) :=
  congrArg (fun g => (DC.Hom.f g) x) m

lemma parallel_proj (x) :
    (X.parallel Y b).f (X.proj.f x) = Y.proj.f (b.f x) := by
  have hh : ∀ z ∈ X.i.range.space, b.f z ∈ Y.i.range.space := by
    rintro _ ⟨w,rfl⟩
    exact ⟨_,(m.value w).symm⟩
  rw [parallel,dite_eq_left hh]
  exact b.mapQ_proj _ _ hh x

lemma pass_ink (x) : X.pass Y b (X.ink x) = Y.ink (b.cycles 0 x) :=
  Subtype.ext (m.parallel_proj x)

lemma send_pass (h : X.Sound) (k : Y.Sound) (z) :
    Y.send (X.pass Y b z) = a.H 1 (X.send z) := by
  rw [k.formula,h.formula,LinearMap.comp_apply,pass,← DC.Hom.H_mkH]
  exact (X.short h).δ_naturality (Y.short k) a b _
    (fun x => (m.value x).symm) (fun x => (m.parallel_proj x).symm) ..


lemma comp {a' : Y.low ⟶d Z.low} {b' : Y.high ⟶d Z.high}
    (m' : Y.Maps Z a' b') :
    X.Maps Z (a'.comp a) (b'.comp b) := by
  unfold Maps
  ext x
  change b'.f (b.f (X.i.f x)) = _
  rw [m.value,m'.value]
  rfl

lemma pass_pass {a' : Y.low ⟶d Z.low} {b' : Y.high ⟶d Z.high}
    (m' : Y.Maps Z a' b') (z) :
    Y.pass Z b' (X.pass Y b z) = X.pass Z (b'.comp b) z := by
  obtain ⟨x,hx⟩ := X.proj_surjective z.val
  apply Subtype.ext
  change (Y.parallel Z b').f ((X.parallel Y b).f z.val) =
    (X.parallel Z _).f z.val
  rw [← hx,m.parallel_proj,m'.parallel_proj,(m.comp m').parallel_proj]
  rfl

end Maps
end Stripe

end OAI.NumberTheory.Langlands.BlochKato.TP.FIN
