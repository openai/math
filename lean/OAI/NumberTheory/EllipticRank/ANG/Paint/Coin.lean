module

public import OAI.NumberTheory.EllipticRank.LEX.Refine

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.EllipticRank.ANG

open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof Config Spectrum LEX LEX.Env Filter

lemma pay_tint [WAPI] {E : Env} {τ : E.Trace} {X : Exact E.Ω} {A B : Type}
    (est : Estate E.kit)
    (g : τ.Good X) {f : E.Ω → A} {v : E.Ω → B}
    (l : τ.Live X f) (t : τ.Live X v)
    (o : Function.Surjective f) :
    ∀ᶠ c in E.charts, ∃ y : Station E.C A,
      E.ht y ≤ (∑ r ∈ τ.roots, r.ht) ∧
      τ.H X (fun u => (f u,v u)) - τ.H X v ≤ E.rate y ∧
      c.Colors f y ∧ c.Tints f v y := by
  let pair := fun u => (f u,v u)
  let h := fun b : Set.range pair => b.val.1
  let k := fun b : Set.range pair => b.val.2
  have oh : Function.Surjective h := .of_comp (show Function.Surjective (h ∘ wrap pair) from o)
  filter_upwards [g.mint_cast est (l.pair t).wrap (wrap_onto pair)] with c
    ⟨x,p,co,ca⟩
  let j := x.ready.residual k
  have sj : x.reel.Scripted (x.reel.residual k) id :=
    Reel.attach_scripted _ good_send
  let r := j.flight oh good_zero
  refine ⟨r.box,?_,?_,(co.post j sj).post r (Reel.flight_scripted _ _ good_zero),?_⟩
  · have b : j.ht ≤ x.ready.ht :=
      sub_le_sub (x.ready.residual_pot k) ((x.ready.residual_ext k).cap x.ready j)
    have e : E.ht x ≤ ∑ r ∈ τ.roots, r.ht := by simpa using p.height ∅
    exact le_trans (div_le_div_of_nonneg_right ((j.short_ht oh).trans b) E.Z_pos.le) e
  · calc
      _ ≤ τ.H X (wrap pair) - E.value x k :=
        sub_le_sub (g.H_mono (l.pair t).wrap (fun _ _ => congrArg Subtype.val)) (p.value_le k)
      _ = E.rate j.box := by
        rw [← p.rate]
        change _ = (x.reel.residual k).e * _
        rw [(x.ready.residual_result k).2,sub_mul]
        rfl
      _ ≤ E.value j.box h + E.value j.box k := E.value_pair j.box h k Subtype.val_injective
      _ = _ := by
        change (x.reel.residual k).H h * _ + (x.reel.residual k).H k * _ =
          ((x.reel.residual k).flight h 0).e * _
        rw [x.ready.residual_trivial,zero_mul,add_zero,(j.flight_result oh good_zero).2]
  · obtain ⟨carry,v⟩ := est.traffic.residual x.ready k
    exact ⟨j.box,(show Desk.Carries .. from ca).trans carry,v,est.traffic.flight j oh good_zero⟩

end OAI.NumberTheory.EllipticRank.ANG
