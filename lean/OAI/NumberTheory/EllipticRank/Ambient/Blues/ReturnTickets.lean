module
public import OAI.NumberTheory.EllipticRank.Ambient.Blues.InkCart

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square Gate Gems FQ
set_option synthInstance.maxSize 4096

open NSA HX Growth ScaleSeq
open scoped Performance
attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi
namespace Run
variable (z : Run)

open Filter HX.Obj
variable [PrismAPI] [z.toPlayhouse.OffBook]
variable {s t : Slot} {x y : ℝˢ} {A : z.Col}

variable [z.Starry] [Spectrum.WAPI]

abbrev lane (x : ℝˢ) (i : Quota) : z.V x ⟶ₕ z.castBox x :=
  Hom.single (fun _ => z.V x) i

def samples (a : (z.castBox x).El ⊤) :=
  ∃ (i : Quota), ∃ p, a = z.lane x i p

local instance : (⊤ : Obs z.G).q.Small Quota := inferInstanceAs (z.G.Small Quota)

omit [z.Starry] [Spectrum.WAPI] in
lemma gen (U : (z.castBox x).Sub)
    (h : ∀ a, z.samples a → a ∈ₕ U) : U = ⊤ := by
  apply top_unique
  rw [Sub.le_iff]
  intro a _
  rw [←El.sum_single_eval a]
  exact U.sum_mem (fun i => h _ ⟨i,_,rfl⟩)

variable (p : Printing z.sheets)

abbrev targetCart (c : Quote) (f : z.cfg.Cart) :=
  (z.club p).maskCols c.s c.x c.y f ⊥

lemma target_lane {c : Quote} {f : z.cfg.Cart} (i : Quota)
    (a : (z.V c.x).El ⊤) (b : (z.V c.y).El ⊤) :
    (z.lane c.x i a).pair b ∈ₕ z.targetCart p c f ↔
      z.br c.s (f i) (z.ev c.s c.x a) = z.ev c.s c.y b := by
  rw [targetCart,Plates.maskCols, Hom.mem_preimage, Sub.mem_bot, Plates.emitCols,
    Hom.copair_apply,El.fst_pair,El.snd_pair,
    Hom.neg_apply,lane,Hom.copi_single,Hom.comp_apply,neg_add_eq_zero]
  rfl

lemma target_vert (c : Quote) (f : z.cfg.Cart) :
    (z.targetCart p c f).vert = (z.ev c.s c.y).ker := by
  ext b
  have e := z.target_lane p (c := c) (f := f) (z.ticketNo 0) 0 b
  rw [Hom.apply_zero, Hom.apply_zero, Hom.apply_zero] at e
  rw [Sub.mem_vert,e,Hom.mem_ker,eq_comm]

variable (sale : z.NilSale)
include sale

/-- Mask realization. Use `sold_out`: cable implies mask on generating
 sample (singles), then cable has dimension big enough to force equality globally. -/
lemma sold_cart {c : Quote} {f : z.cfg.Cart}
    (hc : z.cfg.Client c) (hf : z.cfg.Filled c f) :
    z.castCart c f = z.targetCart p c f := by
  obtain ⟨_,y⟩ := hc.wide rfl
  refine sold_out (sample := z.samples)
    ⟨z.ticketNo 0,0,(Hom.apply_zero _).symm⟩ z.gen ?_ ?_
  · rintro a b ⟨i,t,rfl⟩ m
    have h := z.castCart_lane sale hc hf _ _ m i
      (fun j ne => Hom.eval_single_of_ne ne)
    rw [lane,Hom.eval_single_self] at h
    exact (z.target_lane ..).mpr h
  · exact mask_fee _
      (z.ev_epi (z.lamp_live hc.live) y.1.strip (hc.live.lt.le.trans y.2))
      (z.target_vert p c f) (z.castCart_dim sale hc hf)

lemma cart_zone {c : Quote} {f : z.cfg.Cart}
    (hc : z.cfg.Client c) (hf : z.cfg.Filled c f) :
    (z.targetCart p c f).zone = z.cartzone c f := by
  rw [←z.sold_cart p sale hc hf, z.castCart_zone sale hc hf]
