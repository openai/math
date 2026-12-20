module
public import OAI.NumberTheory.BSD.RADCOM.Hub.Sat.ReturnTheory
import OAI.NumberTheory.BSD.RADCOM.Hub.Trim.API
import OAI.NumberTheory.BSD.RADCOM.Cat.UP.LinkCut

/-!
# Returns and completeness

Cardinal control for unrestricted small limits, so by saturation
one has returns (given spectator preservation). Use a return to
transfer completeness of a limit to the monster.
-/

namespace OAI.NumberTheory.BSD.RADCOM.Coh
open Sheet Filter Topology
open Cardinal hiding mk

universe u

variable {k : Cardinal.{1}} {W V : Coh} [W.Core] [V.Core]

section weight

/-!
Coding ≤ κ using small-index families; need the family only on
an ultrafilter-large set. Replace all entries with codes in one fixed
type (`k.out`).
-/

variable {ι : Type u} [Small.{0} ι] {U : Ultrafilter ι}

private lemma small_covered {T : Type 1} (hk : SaturationCard k)
    (s : Type 1) (hs : #s ≤ k) (R : ((ι → s) → T → Prop)) :
    ∃ t : Set T, #t ≤ k ∧ (∀ x ∈ t, ∃ a, R a x) ∧ ∀ a, (∃ x, R a x) → ∃ x ∈ t, R a x := by
  obtain ⟨j,⟨e⟩⟩ := Small.equiv_small.{0} (α := ι)
  let I := {a : j → s // ∃ x, R (a ∘ e) x}
  choose f hf using fun i : I => i.property
  refine ⟨Set.range f, mk_range_le.trans ?_, ?_, ?_⟩
  · refine (mk_subtype_le _).trans ?_
    rw [mk_arrow, Cardinal.lift_uzero]
    exact (power_le_power_right hs).trans (hk.pow j)
  · rintro _ ⟨i,rfl⟩
    exact ⟨_, hf i⟩
  · intro a h
    have g : (a ∘ e.symm) ∘ e = a := by ext; simp
    let i : I := ⟨a ∘ e.symm, by rw [g]; exact h⟩
    exact ⟨f i,⟨i,rfl⟩, g ▸ hf i⟩

private lemma decoder {T : Type 1} (s : Set T) (h : #s ≤ k) [Nonempty T] :
    ∃ d : k.out → T, s ⊆ Set.range d := by
  classical
  obtain ⟨e⟩ : #s ≤ #(k.out) := (mk_out k).symm ▸ h
  refine ⟨Function.extend e Subtype.val (fun _ => Classical.ofNonempty), fun t ht => ?_⟩
  exact ⟨e ⟨t,ht⟩, e.injective.extend_apply ..⟩

variable [Small.{1} ι] [UPTheory]
variable (L : Limit U (fun _ => W) V)

omit [Small.{0} ι] [W.Core] [V.Core] in
/-- Elementary passing of bundle isomorphisms. -/
private lemma pass_iso (a b : L.BLink)
    (h : ∀ᶠ i in U, ∃ f : W.C.Arr, (f :ₒ a.src i ⟶ b.src i) ∧ f.Iso) :
    ∃ f : V.C.Arr, (f :ₒ a.tgt ⟶ b.tgt) ∧ f.Iso := by
  obtain ⟨f,h⟩ := h.choice
  have p := Ultra.BundleLaws.arr a b (h.mono fun _ h => h.1)
  refine ⟨_,p.on,?_⟩
  constructor
  · have q := Ultra.BundleLaws.arr b 0 (f := fun i => (b.src i).zero 0)
      (.of_forall fun _ => ⟨rfl, rfl⟩)
    refine (Ultra.BundleLaws.short p q ?_).mono
    filter_upwards [h] with i hi
    exact ⟨⟨hi.1.tgt, by rw [hi.2.epi.im, hi.1.tgt, Ob.ker_zero]⟩,
      hi.2.mono, by simp [Arr.Epi]⟩
  · have q := Ultra.BundleLaws.arr 0 a (f := fun i => Ob.zero 0 (a.src i))
      (.of_forall fun _ => ⟨rfl, rfl⟩)
    refine (Ultra.BundleLaws.short q p ?_).epi
    filter_upwards [h] with i hi
    exact ⟨⟨hi.1.src.symm, by rw [hi.2.mono.ker, Ob.im_zero]⟩,
      by simp [Arr.Mono], hi.2.epi⟩

include L
omit [W.Core] [V.Core]
private lemma limit_weight (hk : SaturationCard k) (h : W.Weight k) : V.Weight k where
  bundle := by
    obtain ⟨s,size,_,cov⟩ := h.bundle
    let R (x : ι → s) (A : V.C.Ob) : Prop :=
      ∃ a : L.BLink, a.tgt = A ∧ ∀ᶠ i in U,
        ∃ f : W.C.Arr, (f :ₒ a.src i ⟶ (x i).val) ∧ f.Iso
    obtain ⟨t,ts,tt,tc⟩ := small_covered hk s size R
    refine ⟨t,ts,?_,?_⟩
    · intro A hA
      obtain ⟨_,a,rfl,_⟩ := tt _ hA
      exact a.bundle_tgt
    · intro A hA
      obtain ⟨a,rfl⟩ := L.surj_tgt hA
      obtain ⟨x,hx⟩ : ∃ x : ι → s, ∀ᶠ i in U, ∃ f : W.C.Arr,
          (f :ₒ a.src i ⟶ (x i).val) ∧ f.Iso := by
        refine Filter.Eventually.choice (l := U)
          (r := fun i x => ∃ f : W.C.Arr, (f :ₒ a.src i ⟶ (x : s).val) ∧ f.Iso) ?_
        filter_upwards [a.bundle_src] with i hi
        obtain ⟨B,sB,f⟩ := cov _ hi
        exact ⟨⟨B,sB⟩, f⟩
      obtain ⟨B,tB,b,rfl,hb⟩ := tc x ⟨_, a,rfl,hx⟩
      refine ⟨_,tB,pass_iso L a b ?_⟩
      filter_upwards [hx,hb] with i
      rintro ⟨f,o,hf⟩ ⟨g,p,hg⟩
      exact ⟨g.inv ⊚ f, by wt, by wt⟩
  cut A hA := by
    obtain ⟨a,rfl⟩ := L.surj_tgt hA
    obtain ⟨d,hd⟩ : ∃ d : ι → k.out → W.G.Cut,
        ∀ᶠ i in U, Set.Iic (a.g.src i).full ⊆ Set.range (d i) := by
      refine Filter.Eventually.choice (l := U)
        (r := fun i di => Set.Iic (a.g.src i).full ⊆ Set.range di) ?_
      filter_upwards [a.bundle_src, a.eta_src] with i hi he
      rw [← he]
      exact decoder _ (h.cut _ hi)
    obtain ⟨t,ts,_,tc⟩ := small_covered hk k.out (mk_out k).le
      (fun c X => a.g.cut (fun i => d i (c i)) = X)
    rw [a.eta_tgt]
    suffices Set.Iic a.g.tgt.full ⊆ t from (mk_subtype_mono this).trans ts
    intro X x
    obtain ⟨Y,y,p⟩ := a.g.cut_surj_all x
    obtain ⟨c,hc⟩ := (hd.mono fun i h => h (y i)).choice
    have p' := (p.congr (hc.mono fun _ h => h.symm)).eq
    obtain ⟨Z,tZ,eZ⟩ := tc c ⟨X,p'⟩
    rwa [← p', eZ]

end weight

section completeness

variable {F : Strong W V}

private lemma rtc [V.TorComplete] (ret : Returns F) : W.TorComplete where
  completeOn {A} tor := by
    refine ⟨tor.strict, fun a h hh => ?_⟩
    obtain ⟨D,c,d,t,r,e,p⟩ := ret <|
      (W.near_c_ob A).and (W.near_forall fun n => W.near_c_cut (a n))
    rw [← r.roundtrip_eq.c_ob] at e
    let : D.TorComplete := r.via.trim_torComplete_iff.mp inferInstance
    have tt := TorComplete.completeOn (r.up.tor tor)
    obtain ⟨x,hx,l⟩ :=
      tt.complete (r.up.c.cut ∘ a) (fun n => r.up.c.cut_le_fullT (h n)) (by
        simpa only [Function.comp_apply, r.up.charge_d1 (h _) (h _)] using hh)
    refine ⟨r.back.c.cut x, by rw [← e]; exact r.back.c.cut_le_fullT hx, ?_⟩
    have eq : (fun i => W.charge.d1 (a i) (r.back.c.cut x)) =
        fun i => D.charge.d1 (r.up.c.cut (a i)) x := by
      funext i
      rw [← r.back.charge_d1 (r.up.c.cut_le_fullT (h i)) hx, r.roundtrip_eq.c_cut, p]
    rw [eq]
    exact l

private lemma rfc [V.FormComplete] (ret : Returns F) : W.FormComplete where
  inc f c h hh := by
    obtain ⟨D,w,d,t,r,p⟩ := ret (W.near_forall fun n => W.near_c_ob (f n))
    let : D.FormComplete := r.via.trim_formComplete
    obtain ⟨A,g,e⟩ := FormComplete.inc (r.up.c.ob ∘ f) c (fun n => r.up.below (h n))
      (by simpa only [Function.comp_def,r.up.d])
    refine ⟨_, fun n => ?_, (r.back.d A).trans e⟩
    rw [← p n, ← r.roundtrip_eq.c_ob]
    exact r.back.below (g n)
  dec f c h hh := by
    obtain ⟨D,w,d,t,r,p⟩ := ret (W.near_forall fun n => W.near_c_ob (f n))
    let : D.FormComplete := r.via.trim_formComplete
    obtain ⟨A,g,e⟩ := FormComplete.dec (r.up.c.ob ∘ f) c (fun n => r.up.below (h n))
      (by simpa only [Function.comp_def,r.up.d])
    refine ⟨_, fun n => ?_, (r.back.d A).trans e⟩
    rw [← p n, ← r.roundtrip_eq.c_ob]
    exact r.back.below (g n)

end completeness

/-- The constant strong embedding preserves spectator tests. -/
public class ConstSpect : Prop where
  spect {ι : Type u} [Small.{1} ι] [UPTheory] {U : Ultrafilter ι} [FreeUl U]
    {W V : Coh} [W.Core] [V.Core]
    (L : Limit U (fun _ => W) V) (D : L.Const) : D.toStrong.Spect

private lemma const_returns [W.Monster] [ConstSpect.{u}]
    {ι : Type u} [Small.{0} ι] [Small.{1} ι] [UPTheory] {U : Ultrafilter ι} [FreeUl U]
    (L : Limit U (fun _ => W) V) (D : L.Const) :
    Returns D.toStrong := by
  obtain ⟨_,h⟩ := Monster.some (W := W)
  exact h.returns _ (ConstSpect.spect L D) (limit_weight L h.toSaturationCard h.weight)

public theorem provideReturnTheory [ConstSpect.{u}] [ConstSpect.{0}] [UPTheory]
    [Limit.Theory.{0}] [Limit.DiagTheory.{0}] : ReturnTheory.{u} where
  returns L D := const_returns.{u} L D
  complete W _ _ := by
    let U : Ultrafilter ℕ := Ultrafilter.of atTop
    have : FreeUl U := FreeUl.of_nat (Ultrafilter.of_le _)
    obtain ⟨V,_,L⟩ := Limit.Theory.exists_limit U (fun _ => W)
    obtain ⟨L⟩ := L
    have := L.formComplete
    have := L.torComplete
    have r := const_returns L L.const
    exact ⟨rfc r, rtc r⟩

end OAI.NumberTheory.BSD.RADCOM.Coh
