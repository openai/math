module
public import OAI.NumberTheory.BSD.C09.Chart.Call
public import OAI.NumberTheory.BSD.C12.Amp.Affine

/-!
# Degree and call growth for VB families on charts

Applies in particular to exact families represented in charts,
including refinements by cut charges.
-/

@[expose] public section

namespace OAI.NumberTheory.BSD.Chart

open ShaFiniteness Stage AG VB

variable {X : Space} {G : Stage} [G.Full] {P : Palette G}

structure Family (D : Chart P) (x : VB X → P.Expr)
    (F : ∀ {V W : VB X}, (V ⟶ᵥ W) → (P.obj (x V) ⟶ₒ P.obj (x W))) : Prop where
  satMono {V W : VB X} {f : V ⟶ᵥ W} (hf : f.Inj) : D.SatMono (x V) (x W) (F f)
  strictEpi {V W : VB X} {f : V ⟶ᵥ W} (hf : f.Surj) : D.StrictEpi (x V) (x W) (F f)
  ses {U V W : VB X} {f : U ⟶ᵥ V} {g : V ⟶ᵥ W} (h : SES f g) :
    (F f).range = (F g).ker
  section_comp {V W : VB X} {g : V ⟶ᵥ W} {r : W ⟶ᵥ V} (h : g.comp r = W.id) :
    (F g).comp (F r) = (P.obj (x W)).id

namespace Family

variable {D : Chart P} {x : VB X → P.Expr}
  {F : ∀ {V W : VB X}, (V ⟶ᵥ W) → (P.obj (x V) ⟶ₒ P.obj (x W))}
  (h : D.Family x F)
include h

lemma injGrowth_call (s : ℝ) : InjGrowth (fun V => (D.d (x V)).call s) where
  prod V W :=
    (h.satMono (inj_inl V W)).split_call (h.strictEpi (surj_snd V W))
      (h.ses (ses_inl_snd V W)) (h.satMono (inj_inr V W)) (h.section_comp snd_inr) s
  mono hf := (h.satMono hf).call_le s

lemma surjGrowth_put (s : ℝ) : SurjGrowth (fun V => (D.d (x V)).put s) where
  prod V W :=
    (h.satMono (inj_inl V W)).split_put (h.strictEpi (surj_snd V W))
      (h.ses (ses_inl_snd V W)) (h.satMono (inj_inr V W)) (h.section_comp snd_inr) s
  mono hf := (h.strictEpi hf).put_le s

lemma isDegree : IsDegree (fun V => (D.d (x V)).d ⊤) where
  ses he := by
    rw [(h.strictEpi he.surj).d_eq, (h.satMono he.inj).d_eq, h.ses he]
  mono hc := by
    have ca := (h.injGrowth_call 0).covers hc
    have pu := (h.surjGrowth_put 0).covers hc
    rw [Degree.put_eq, Degree.put_eq] at pu
    linarith only [ca,pu]

end BSD.Chart.Family
