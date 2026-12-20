module
public import OAI.NumberTheory.BSD.RADCOM.C03.Limit.BArr
public import OAI.NumberTheory.BSD.RADCOM.C03.Limit.LinkOps

/-!
# Arrows on torsion links
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh.Ultra
open Sheet Filter Topology

variable {ι : Type*} [Small.{1} ι] [UPTheory]
variable {U : Ultrafilter ι} {W : ι → Coh} {V : Coh} {L : Ultra U W V}

namespace TLink

theorem p_on (x : L.TLink) : ∀ᶠ i in U, x.p i :ₒ x.num.src i ⟶ x.src i :=
  x.frac.host.mono fun _ hi => hi.2.1

theorem q_on (x : L.TLink) : x.q :ₒ x.num.tgt ⟶ x.tgt := x.frac.on

variable {x y z w : L.TLink} {f g : ∀ i, (W i).C.Arr} {f' g' : V.C.Arr}
variable {A : ∀ i, (W i).C.Cut} {B : V.C.Cut} {a b : L.BLink}
variable [L.FractionLaws]

theorem Arr.src (h : x.Arr y f f') : f'.src = x.tgt := h.on.src
theorem Arr.tgt (h : x.Arr y f f') : f'.tgt = y.tgt := h.on.tgt

section
variable [L.ArrowLaws]

theorem arr_self (x y : L.TLink) (h : ∀ᶠ i in U, f i :ₒ x.src i ⟶ y.src i) :
    x.Arr y f (x.arr y f) :=
  Classical.epsilon_spec (ArrowLaws.total x y h)

namespace Arr

theorem map (h : x.Arr y f f') (k : x.Cut A B) :
    y.Cut (fun i => (f i).map (A i)) (f'.map B) :=
  ArrowLaws.map h k

theorem comap (h : x.Arr y f f') (k : y.Cut A B) :
    x.Cut (fun i => (f i).comap (A i)) (f'.comap B) :=
  ArrowLaws.comap h k

theorem comp (h : y.Arr z g g') (k : x.Arr y f f') :
    x.Arr z (fun i => g i ⊚ f i) (g' ⊚ f') :=
  ArrowLaws.comp h k

theorem plus (h : x.Arr y f f') (k : z.Arr w g g') :
    (x.plus z).Arr (y.plus w) (fun i => f i ⊞ g i) (f' ⊞ g') :=
  ArrowLaws.plus h k

theorem mul (h : x.Arr y f f') (k : z.Arr w g g') :
    (x * z).Arr (y * w) (fun i => f i * g i) (f' * g') :=
  ArrowLaws.mul h k

theorem mulLeft (h : x.Arr y f f') (k : a.Arr b g g') :
    (x.mulLeft a).Arr (y.mulLeft b) (fun i => g i * f i) (g' * f') :=
  ArrowLaws.mul_left k h

theorem mulRight (h : x.Arr y f f') (k : a.Arr b g g') :
    (x.mulRight a).Arr (y.mulRight b) (fun i => f i * g i) (f' * g') :=
  ArrowLaws.mul_right h k

end Arr

theorem Cut.incl (h : x.Cut A B) :
    h.sub.Arr x (fun i => (x.src i).incl (A i)) (x.tgt.incl B) :=
  ArrowLaws.incl h

theorem Cut.proj (h : x.Cut A B) :
    x.Arr h.quot (fun i => (x.src i).proj (A i)) (x.tgt.proj B) :=
  ArrowLaws.proj h

end
variable [L.CutLaws]

namespace Arr

theorem unique (h : x.Arr y f f') (k : x.Arr y f g') : f' = g' :=
  (Sheet.Arr.graph_inj (h.on.par k.on)).mp (h.graph.unique k.graph)

theorem congr (h : x.Arr y f f') (e : ∀ᶠ i in U, f i = g i) : x.Arr y g f' :=
  ⟨(h.host.and e).mono (fun _ ⟨hi,he⟩ => he ▸ hi), h.on,
   h.graph.congr (e.mono fun _ hi => congrArg _ hi)⟩

theorem eq_of (h : x.Arr y f f') (k : x.Arr y g g') (e : ∀ᶠ i in U, f i = g i) :
    f' = g' :=
  (h.congr e).unique k

theorem eq (h : x.Arr y f f') : x.arr y f = f' :=
  h.unique (Classical.epsilon_spec ⟨_,h⟩) |>.symm

theorem square (m : x.num.Arr y.num f f')
    (p : ∀ᶠ i in U, (g i :ₒ x.src i ⟶ y.src i) ∧ g i ⊚ x.p i = y.p i ⊚ f i)
    (on : g' :ₒ x.tgt ⟶ y.tgt) (q : g' ⊚ x.q = y.q ⊚ f') :
    x.Arr y g g' :=
  CutLaws.square m p on q

open Sheet.Arr

theorem id (x : L.TLink) : x.Arr x (fun i => (x.src i).id) x.tgt.id := by
  refine square (BLink.Arr.id x.num) ?_ ⟨rfl,rfl⟩ ?_
  · filter_upwards [x.p_on] with i h
    exact ⟨⟨rfl,rfl⟩, by rw [id_comp h.tgt, comp_id h.src]⟩
  · rw [id_comp x.q_on.tgt, comp_id x.q_on.src]

theorem zero (x y : L.TLink) :
    x.Arr y (fun i => (x.src i).zero (y.src i)) (x.tgt.zero y.tgt) := by
  refine square (BLink.Arr.zero x.num y.num) ?_ ⟨rfl,rfl⟩ ?_
  · filter_upwards [x.p_on,y.p_on] with i hx hy
    exact ⟨⟨rfl,rfl⟩, by simp [hx.src,hy.tgt]⟩
  · simp [x.q_on.src,y.q_on.tgt]

section
variable [∀ i, (W i).Strict] [V.Strict]

theorem fst (x y : L.TLink) :
    (x.plus y).Arr x (fun i => (x.src i).fst (y.src i)) (x.tgt.fst y.tgt) := by
  refine square (BLink.Arr.fst x.num y.num) ?_ ⟨rfl,rfl⟩ ?_
  · filter_upwards [x.p_on,y.p_on] with i hx hy
    refine ⟨⟨rfl,rfl⟩,?_⟩
    rw [p_plus, fst_plus hx.tgt hy.tgt, hx.src, hy.src]
  · rw [q_plus, fst_plus x.q_on.tgt y.q_on.tgt, x.q_on.src, y.q_on.src]

theorem snd (x y : L.TLink) :
    (x.plus y).Arr y (fun i => (x.src i).snd (y.src i)) (x.tgt.snd y.tgt) := by
  refine square (BLink.Arr.snd x.num y.num) ?_ ⟨rfl,rfl⟩ ?_
  · filter_upwards [x.p_on,y.p_on] with i hx hy
    refine ⟨⟨rfl,rfl⟩,?_⟩
    rw [p_plus, snd_plus hx.tgt hy.tgt, hx.src, hy.src]
  · rw [q_plus, snd_plus x.q_on.tgt y.q_on.tgt, x.q_on.src, y.q_on.src]

theorem inl (x y : L.TLink) :
    x.Arr (x.plus y) (fun i => (x.src i).inl (y.src i)) (x.tgt.inl y.tgt) := by
  refine square (BLink.Arr.inl x.num y.num) ?_ ⟨rfl,rfl⟩ ?_
  · filter_upwards [x.p_on,y.p_on] with i hx hy
    refine ⟨⟨rfl,rfl⟩,?_⟩
    rw [p_plus, plus_inl hx.src hy.src, hx.tgt, hy.tgt]
  · rw [q_plus, plus_inl x.q_on.src y.q_on.src, x.q_on.tgt, y.q_on.tgt]

theorem inr (x y : L.TLink) :
    y.Arr (x.plus y) (fun i => (x.src i).inr (y.src i)) (x.tgt.inr y.tgt) := by
  refine square (BLink.Arr.inr x.num y.num) ?_ ⟨rfl,rfl⟩ ?_
  · filter_upwards [x.p_on,y.p_on] with i hx hy
    refine ⟨⟨rfl,rfl⟩,?_⟩
    rw [p_plus, plus_inr hx.src hy.src, hx.tgt, hy.tgt]
  · rw [q_plus, plus_inr x.q_on.src y.q_on.src, x.q_on.tgt, y.q_on.tgt]

theorem swap (x y : L.TLink) :
    (x * y).Arr (y * x) (fun i => (x.src i).swap (y.src i)) (x.tgt.swap y.tgt) := by
  refine square (BLink.Arr.swap x.num y.num) ?_ (Ob.swap_on ..) ?_
  · filter_upwards [x.p_on,y.p_on] with i hx hy
    exact ⟨Ob.swap_on .., Ob.swap_nat_on hx hy⟩
  · exact Ob.swap_nat_on x.q_on y.q_on

theorem swapLeft (a : L.BLink) (x : L.TLink) :
    (x.mulLeft a).Arr (x.mulRight a)
      (fun i => (a.src i).swap (x.src i)) (a.tgt.swap x.tgt) := by
  refine square (BLink.Arr.swap a x.num) ?_ (Ob.swap_on ..) ?_
  · filter_upwards [x.p_on] with i hx
    exact ⟨Ob.swap_on .., Ob.swap_nat_on ⟨rfl,rfl⟩ hx⟩
  · exact Ob.swap_nat_on ⟨rfl,rfl⟩ x.q_on

theorem swapRight (x : L.TLink) (a : L.BLink) :
    (x.mulRight a).Arr (x.mulLeft a)
      (fun i => (x.src i).swap (a.src i)) (x.tgt.swap a.tgt) := by
  refine square (BLink.Arr.swap x.num a) ?_ (Ob.swap_on ..) ?_
  · filter_upwards [x.p_on] with i hx
    exact ⟨Ob.swap_on .., Ob.swap_nat_on hx ⟨rfl,rfl⟩⟩
  · exact Ob.swap_nat_on x.q_on ⟨rfl,rfl⟩

end

theorem id_neg (x : L.TLink) : x.Arr x (fun i => -(x.src i).id) (-x.tgt.id) := by
  refine square (BLink.Arr.id x.num).neg ?_ ⟨rfl,rfl⟩ ?_
  · filter_upwards [x.p_on] with i hx
    exact ⟨⟨rfl,rfl⟩, by rw [neg_comp, comp_neg, id_comp hx.tgt, comp_id hx.src]⟩
  · rw [neg_comp, comp_neg, id_comp x.q_on.tgt, comp_id x.q_on.src]

variable [L.ArrowLaws]

theorem neg (h : x.Arr y f f') : x.Arr y (fun i => -f i) (-f') := by
  have k := (id_neg y).comp h
  rw [neg_comp, id_comp h.tgt] at k
  exact k.congr (h.host.mono fun _ hi => by rw [neg_comp, id_comp hi.tgt])

section
variable [∀ i, (W i).Strict] [V.Strict]

theorem pair (h : x.Arr y f f') (k : x.Arr z g g') :
    x.Arr (y.plus z) (fun i => (f i).pair (g i)) (f'.pair g') := by
  have p := h.host.and k.host
  obtain ⟨s,t⟩ := ArrowLaws.total x (y.plus z) (p.mono fun _ ⟨hi,ki⟩ => hi.pair ki)
  have e := ((fst y z).comp t).eq_of h
    (p.mono fun _ ⟨hi,ki⟩ => fst_comp_pair hi.tgt ki.tgt)
  have d := ((snd y z).comp t).eq_of k
    (p.mono fun _ ⟨hi,ki⟩ => snd_comp_pair hi.tgt ki.tgt (hi.src.trans ki.src.symm))
  rwa [← e, ← d, pair_eta (show s.tgt = y.tgt ⊞ z.tgt from t.tgt)]

theorem copair (h : x.Arr z f f') (k : y.Arr z g g') :
    (x.plus y).Arr z (fun i => (f i).copair (g i)) (f'.copair g') := by
  have p := h.host.and k.host
  obtain ⟨s,t⟩ := ArrowLaws.total (x.plus y) z (p.mono fun _ ⟨hi,ki⟩ => hi.copair ki)
  have e := (t.comp (inl x y)).eq_of h
    (p.mono fun _ ⟨hi,ki⟩ => copair_inl hi.src ki.src)
  have d := (t.comp (inr x y)).eq_of k
    (p.mono fun _ ⟨hi,ki⟩ => copair_inr hi.src ki.src (hi.tgt.trans ki.tgt.symm))
  rwa [← e, ← d, copair_eta (show s.src = x.tgt ⊞ y.tgt from t.src)]

theorem add (h : x.Arr y f f') (k : x.Arr y g g') :
    x.Arr y (fun i => f i + g i) (f' + g') := by
  have t := ((id y).copair (id y)).comp (h.pair k)
  rw [copair_pair h.tgt k.tgt, id_comp h.tgt, id_comp k.tgt] at t
  refine t.congr ?_
  filter_upwards [h.host, k.host] with i hi ki
  rw [copair_pair hi.tgt ki.tgt, id_comp hi.tgt, id_comp ki.tgt]

theorem sub (h : x.Arr y f f') (k : x.Arr y g g') :
    x.Arr y (fun i => f i - g i) (f' - g') :=
  h.add k.neg

end

theorem im (h : x.Arr y f f') : y.Cut (fun i => (f i).im) f'.im := by
  rw [← map_full h.src]
  exact (h.map (Cut.full _)).congr (h.host.mono fun _ hi => map_full hi.src)

theorem ker (h : x.Arr y f f') : x.Cut (fun i => (f i).ker) f'.ker :=
  h.comap (Cut.bot _)

theorem mono (h : x.Arr y f f') (e : ∀ᶠ i in U, (f i).Mono) : f'.Mono :=
  h.ker.eq_of (Cut.bot _) e

theorem epi (h : x.Arr y f f') (e : ∀ᶠ i in U, (f i).Epi) : f'.Epi := by
  rw [Epi, h.tgt]
  refine h.im.eq_of (Cut.full _) ?_
  filter_upwards [h.host,e] with i hi ki
  rw [← hi.tgt]; exact ki

theorem iso (h : x.Arr y f f') (e : ∀ᶠ i in U, (f i).Iso) : f'.Iso :=
  ⟨h.mono (e.mono fun _ hi => hi.1), h.epi (e.mono fun _ hi => hi.2)⟩

theorem exact_of (h : x.Arr y f f') (k : y.Arr z g g')
    (e : ∀ᶠ i in U, Exact (f i) (g i)) : Exact f' g' :=
  ⟨h.tgt.trans k.src.symm, h.im.eq_of k.ker (e.mono fun _ hi => hi.eq)⟩

theorem short (h : x.Arr y f f') (k : y.Arr z g g')
    (e : ∀ᶠ i in U, ShortExact (f i) (g i)) : ShortExact f' g' :=
  ⟨h.exact_of k (e.mono fun _ hi => hi.toExact), h.mono (e.mono fun _ hi => hi.mono),
   k.epi (e.mono fun _ hi => hi.epi)⟩

theorem of_mono (k : y.Arr z g g') (m : g'.Mono)
    (host : ∀ᶠ i in U, f i :ₒ x.src i ⟶ y.src i)
    (on : f' :ₒ x.tgt ⟶ y.tgt)
    (h : x.Arr z (fun i => g i ⊚ f i) (g' ⊚ f')) :
    x.Arr y f f' := by
  obtain ⟨u,t⟩ := ArrowLaws.total x y host
  have := m.cancel (t.tgt.trans k.src.symm) (on.tgt.trans k.src.symm) ((k.comp t).unique h)
  rwa [← this]

theorem of_epi (k : x.Arr y g g') (m : g'.Epi)
    (host : ∀ᶠ i in U, f i :ₒ y.src i ⟶ z.src i)
    (on : f' :ₒ y.tgt ⟶ z.tgt)
    (h : x.Arr z (fun i => f i ⊚ g i) (f' ⊚ g')) :
    y.Arr z f f' := by
  obtain ⟨u,t⟩ := ArrowLaws.total y z host
  have := m.cancel (k.tgt.trans t.src.symm) (k.tgt.trans on.src.symm) ((t.comp k).unique h)
  rwa [← this]

theorem inv (h : x.Arr y f f') (e : ∀ᶠ i in U, (f i).Iso) :
    y.Arr x (fun i => (f i).inv) f'.inv := by
  refine h.of_epi (h.iso e).epi (h.host.mono fun _ hi => by simp [hi.src,hi.tgt])
    (by simp [h.src,h.tgt]) ?_
  rw [(h.iso e).inv_comp, h.src]
  refine (id x).congr ?_
  filter_upwards [h.host,e] with i hi ki
  rw [ki.inv_comp, hi.src]

end Arr

end TLink
end OAI.NumberTheory.BSD.RADCOM.Coh.Ultra
