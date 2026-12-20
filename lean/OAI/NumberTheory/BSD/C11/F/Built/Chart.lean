module

public import OAI.NumberTheory.BSD.C11.F.Built.Basic
public import OAI.NumberTheory.BSD.Cat.Form.ChartBase

/-! Building gradings via exact sequences in degree charts. -/

set_option autoImplicit false

public section
namespace OAI.NumberTheory.BSD
open ShaFiniteness ShaFiniteness.Stage ShaFiniteness.Stage.Obj Degree

variable {G : Stage} [G.Full] {P : Palette G}
  {x y z : P.Expr} {f : P.obj x ⟶ₒ P.obj y} {p : P.obj y ⟶ₒ P.obj z}
  {e : P.obj x ≅ₒ P.obj y}

namespace Chart

variable {D : Chart P}

lemma SatMono.asStep (hf : D.SatMono x y f) : AsStep (D.d x) (D.d y) f.map where
  le_iff {_ _} := by rw [f.gc, Hom.comap_map_of_injective hf.injective]
  convex {a b c} _ h := ⟨f.comap c, by
    rw [Hom.map_comap, inf_eq_right]
    exact h.trans (f.map_mono le_top)⟩
  rank a := by rw [Hom.len_map_of_injective hf.injective, Hom.map_bot, HeckeWeil.AR.len_bot, zero_add]
  reg := hf.reg_map
  d _ := by rw [hf.d_map, Hom.map_bot, d_bot, zero_add]

lemma StrictEpi.asStep (hp : D.StrictEpi y z p) : AsStep (D.d z) (D.d y) p.comap where
  le_iff {_ _} := by rw [← p.gc, Hom.map_comap_of_surjective hp.surjective]
  convex {a b c} h _ := ⟨p.map c, by
    rw [Hom.comap_map, sup_eq_right]
    exact (p.comap_mono bot_le).trans h⟩
  rank a := by
    refine (p.rank _).symm.trans ?_
    have h : p.ker ≤ p.comap a := p.comap_mono bot_le
    rw [Hom.map_comap_of_surjective hp.surjective, inf_eq_right.mpr h, add_comm]
    rfl
  reg := hp.reg_comap
  d := hp.d_comap

end Chart

namespace Degree.BuiltFrom

variable {ι : Type*} {D : ι → Chart P} {ws us : List (Profile ι)}

lemma chart_append
    (hx : BuiltFrom (fun i => (D i).d x) ws)
    (hz : BuiltFrom (fun i => (D i).d z) us)
    (hf : ∀ i, (D i).SatMono x y f)
    (hp : ∀ i, (D i).StrictEpi y z p)
    (he : f.range = p.ker) :
    BuiltFrom (fun i => (D i).d y) (ws ++ us) := by
  have hl := hx.between.map f.map_mono (fun i => (hf i).asStep)
  have hr := hz.between.map p.comap_mono (fun i => (hp i).asStep)
  rw [Hom.map_bot, Hom.map_top, he] at hl
  rw [Hom.comap_top] at hr
  exact hl.append hr

lemma chart_iso
    (h : BuiltFrom (fun i => (D i).d x) ws)
    (he : ∀ i, (D i).Isom x y e) :
    BuiltFrom (fun i => (D i).d y) ws :=
  h.map e.hom.map_mono (fun i => (he i).satMono.asStep)
    e.hom.map_bot (Hom.range_eq_top.mpr e.surjective)

end Degree.BuiltFrom
end OAI.NumberTheory.BSD
