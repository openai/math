module

public import OAI.NumberTheory.BSD.C07.Spin.Valid
public import OAI.NumberTheory.BSD.C07.Spin.Push
import OAI.NumberTheory.BSD.Cat.LinkCut

/-!
# Acting on duets and mosaics

Basic lemmas on the validity of gated Voices and Duets. A valid motion
always acts on a valid duet (by acting on one of its voices); and
similarly on a valid mosaic.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Obj Function
open OAI.NumberTheory.RankCircuits.EC (Geo)

namespace OAI.NumberTheory.BSD.Spin
open C07

variable {C D : Stage} {E : Geo} {K : C.Scalars Kalg} {L : D.Scalars Kalg}
variable {i j : Axis} {p q r : Set ℚ} {F : AddFun C D}

namespace GVoice

variable {X Y Z : ℚ → C.Obj} {u : GVoice X} {v : GVoice Y} {w : GVoice Z}
variable {f : ∀ d, X d ⟶ₒ Y d} {g : ∀ d, Y d ⟶ₒ Z d}

namespace Intertwines

theorem refl : u.Intertwines u E i p (fun d => (X d).id) where
  voice := .refl
  gate _ _ _ := .vid _

theorem comp (hg : v.Intertwines w E i p g) (hf : u.Intertwines v E i p f) :
    u.Intertwines w E i p (fun d => g d ∘ₒ f d) where
  voice := hg.voice.comp hf.voice
  gate A _ hd := (hf.gate A hd).vert (hg.gate A hd)

theorem mono (hf : u.Intertwines v E i p f) (h : q ⊆ p) :
    u.Intertwines v E i q f where
  voice := hf.voice.mono h
  gate A _ hd := hf.gate A (h hd)

theorem congr (hf : u.Intertwines v E i p f) {f'}
    (h : ∀ d ∈ p, f d = f' d) :
    u.Intertwines v E i p f' where
  voice := hf.voice.congr h
  gate A _ hd := by rw [← h _ hd]; exact hf.gate A hd

theorem push (hf : u.Intertwines v E i p f) (F : AddFun C D) :
    (u.push F).Intertwines (v.push F) E i p (fun d => F.map (f d)) where
  voice := hf.voice.push F
  gate A _ hd := (hf.gate A hd).map F

theorem shift (hf : u.Intertwines v E i p f) (s : ℚ) :
    (u.shift s).Intertwines (v.shift s) E i {d | d+s ∈ p} (fun d => f (d+s)) where
  voice := hf.voice.shift s
  gate A _ hd := hf.gate A hd

end Intertwines

theorem inter_push (u : GVoice X) {F' : AddFun C D} (η : F.NatIso F') :
    (u.push F).Intertwines (u.push F') E i p (fun d => (η.app (X d)).hom) where
  voice := Voice.inter_push _ η
  gate _ _ _ := η.sq _

namespace Valid

theorem inter (hu : u.Valid E K i p) (A) :
    u.Intertwines u E i p (u.gate A) where
  voice := hu.gate A
  gate B _ hd := ⟨hu.comm A B hd⟩

theorem mono (hu : u.Valid E K i p) (ne : q.Nonempty) (up : IsUpperSet q) (h : q ⊆ p) :
    u.Valid E K i q where
  voice := hu.voice.mono ne up h
  idem A _ hd := hu.idem A (h hd)
  comm A B _ hd := hu.comm A B (h hd)
  gate A := (hu.gate A).mono h

theorem shift (hu : u.Valid E K i p) (s : ℚ) :
    (u.shift s).Valid E K i {d | d+s ∈ p} where
  voice := hu.voice.shift s
  idem A _ hd := hu.idem A hd
  comm A B _ hd := hu.comm A B hd
  gate A := (hu.gate A).shift s

theorem push_idem (hu : u.Valid E K i p) (F : AddFun C D)
    (A) {d} (hd : d ∈ p) :
    F.map (u.gate A d) ∘ₒ F.map (u.gate A d) = F.map (u.gate A d) := by
  rw [← F.map_comp, hu.idem A hd]

theorem push_comm (hu : u.Valid E K i p) (F : AddFun C D)
    (A B) {d} (hd : d ∈ p) :
    F.map (u.gate A d) ∘ₒ F.map (u.gate B d) =
      F.map (u.gate B d) ∘ₒ F.map (u.gate A d) := by
  rw [← F.map_comp, hu.comm A B hd, F.map_comp]

theorem push (hu : u.Valid E K i p) [F.LExact] [F.RExact] (h : F.Linear K L) :
    (u.push F).Valid E L i p where
  voice := hu.voice.push h
  idem := hu.push_idem F
  comm := hu.push_comm F
  gate A := (hu.gate A).push F

end Valid
end GVoice

namespace GDuet

variable {X Y Z : ℚ → ℚ → C.Obj} {u : GDuet X} {v : GDuet Y}

namespace Valid

theorem va (hu : u.Valid E K i j p r) {e} (he : e ∈ r) :
    (u.va e).Valid E K i p where
  voice := hu.duet.a he
  idem A _ hd := hu.idem A hd he
  comm A B _ hd := hu.comm A B hd he
  gate A := (hu.gate A).a he

theorem swap (hu : u.Valid E K i j p r) :
    u.swap.Valid E K j i r p where
  duet := hu.duet.swap
  idem A _ hd _ he := hu.idem A he hd
  comm A B _ hd _ he := hu.comm A B he hd
  gate A := (hu.gate A).swap

theorem vb (hu : u.Valid E K i j p r) {d} (hd : d ∈ p) :
    (u.vb d).Valid E K j r :=
  hu.swap.va hd

theorem inter_b (hu : u.Valid E K i j p r) {e e'} (he : e ∈ r) (he' : e' ∈ r)
    {t} (ht : t ∈ marks E (j.w (e'-e))) :
    (u.va e).Intertwines (u.va e') E i p (fun d => (u.b d).op e e' t) where
  voice := hu.duet.inter_b he he' ht
  gate A _ hd := (((hu.gate A).b hd).sq he he' ht).flip

theorem mk' (pne : p.Nonempty) (rne : r.Nonempty)
    (ha : ∀ e ∈ r, (u.va e).Valid E K i p)
    (hb : ∀ d ∈ p, (u.vb d).Valid E K j r)
    (comm : ∀ {d d' e e' s t}, d ∈ p → d' ∈ p → e ∈ r → e' ∈ r →
      s ∈ marks E (i.w (d'-d)) → t ∈ marks E (j.w (e'-e)) →
      (u.a e').op d d' s ∘ₒ (u.b d).op e e' t =
        (u.b d').op e e' t ∘ₒ (u.a e).op d d' s) :
    u.Valid E K i j p r where
  duet :=
    { pne := pne
      qne := rne
      a he := (ha _ he).voice
      b hd := (hb _ hd).voice
      comm := comm }
  idem A _ hd _ he := (ha _ he).idem A hd
  comm A B _ hd _ he := (ha _ he).comm A B hd
  gate A :=
    { a he := (ha _ he).gate A
      b hd := (hb _ hd).gate A }

end Valid

theorem Intertwines.va {f} (h : u.Intertwines v E i j p r f)
    {e} (he : e ∈ r) :
    (u.va e).Intertwines (v.va e) E i p (fun d => f d e) where
  voice := h.duet.a he
  gate A _ hd := h.gate A hd he

end GDuet

namespace Motion

/-- When constructing motions need only check the validity and intertwining
of output `Voice`s. The output gate laws then follow. -/
theorem Valid.of_voice {m : Motion F}
    (maps : ∀ {p} {X : ℚ → C.Obj} {v : GVoice X}, v.Valid E K x p →
      (m.run p v).Valid E L x p)
    (natrl : ∀ {p q} {X Y : ℚ → C.Obj} {v : GVoice X} {w : GVoice Y} {s},
      v.Valid E K x p → w.Valid E K x q → (∀ d ∈ p, d+s ∈ q) →
      ∀ {f}, v.Intertwines (w.shift s) E x p f →
        (m.run p v).Intertwines ((m.run q w).shift s) E x p (fun d => F.map (f d))) :
    m.Valid E K L where
  maps {p X v} hv :=
    { voice := maps hv
      idem := hv.push_idem F
      comm := hv.push_comm F
      gate A := by
        have aux {φ : ℚ → ℚ} (hφ : φ = fun d => d + 0)
            {f} (hf : v.Intertwines (v.reparam φ) E x p f) :
            (m.run p v).Intertwines ((m.play p v).reparam φ).toVoice E x p
              (fun d => F.map (f d)) := by
          subst φ
          exact natrl hv hv (by simp) hf
        exact aux (φ := id) (funext fun d => (add_zero d).symm) (hv.inter A) }
  natural_shift hv hw h _ hf :=
    { voice := natrl hv hw h hf
      gate A _ hd := (hf.gate A hd).map F }

theorem Passenger.of_voice [C.Tensor] [D.Tensor] {m : Motion F} {H : AddFun C D}
    {pair : F.Pairing F H}
    (h : ∀ {p} {X : ℚ → C.Obj} {v : GVoice X}, v.Valid E K x p → ∀ Y : C.Obj,
      (m.run p (v.push Y.tensRight)).Intertwines
        ((m.run p v).push (H.obj Y).tensRight) E x p
        (fun d => (pair.iso (X d) Y).hom)) :
    m.Passenger E K pair := by
  intro p X v hv Y
  refine ⟨h hv Y, fun A d _ => ?_⟩
  have sq := pair.nat (v.gate A d) Y.id
  rw [H.map_id] at sq
  exact sq

variable {m n : Motion F}

theorem Concurrent.symm (h : m.Concurrent n E K L) :
    n.Concurrent m E K L :=
  fun hu => (h hu.swap).swap

namespace Valid

variable {X Y : ℚ → ℚ → C.Obj} {u : GDuet X} {v : GDuet Y}

theorem first (hm : m.Valid E K L) [F.LExact] [F.RExact] (h : F.Linear K L)
    (hu : u.Valid E K x j p r) :
    (m.first p u).Valid E L x j p r :=
  .mk' hu.duet.pne hu.duet.qne
    (fun _ he => hm.maps (hu.va he))
    (fun _ hd => (hu.vb hd).push h)
    fun hd hd' he he' hs ht =>
      ((hm.natural (hu.va he) (hu.va he') (Set.Subset.refl p)
        (hu.inter_b he he' ht)).voice hd hd' hs).symm

theorem inter_first (hm : m.Valid E K L)
    (hu : u.Valid E K x j p r) (hv : v.Valid E K x j p r)
    {f} (hf : u.Intertwines v E x j p r f) :
    (m.first p u).Intertwines (m.first p v) E x j p r (fun d e => F.map (f d e)) where
  duet :=
    { a he := (hm.natural (hu.va he) (hv.va he) (Set.Subset.refl p) (hf.va he)).voice
      b hd := (hf.duet.b hd).push F }
  gate A _ hd _ he := (hf.gate A hd he).map F

theorem concurrent_still (hm : m.Valid E K L) [F.LExact] [F.RExact] (h : F.Linear K L) :
    m.Concurrent (still F) E K L :=
  fun hu => hm.first h hu

theorem mosaic (hm : m.Valid E K L) [F.LExact] [F.RExact] (h : F.Linear K L)
    {M} (hM : Mosaic.Valid M E K) :
    (m.mosaic M).Valid E L where
  act A := hm.first h (hM.act A)
  one A B h _ hd _ he := (congrArg F.map (hM.one A B h hd he)).trans (F.map_id _)
  zero A B h _ hd _ he := (congrArg F.map (hM.zero A B h hd he)).trans F.map_zero
  split A B := by
    obtain ⟨f,g,hf,hg,hfg⟩ := hM.split A B
    refine ⟨_,_,hm.inter_first (hM.act _) (hM.act _) hf,hm.inter_first (hM.act _) (hM.act _) hg,?_⟩
    intro d hd e he
    obtain ⟨fi,gi,dis,sup⟩ := hfg d hd e he
    refine ⟨F.map_injective fi,F.map_injective gi, ?_,?_⟩
    · change Disjoint (F.map (f d e)).range (F.map (g d e)).range
      rw [disjoint_iff, ← F.cut_range, ← F.cut_range, ← F.cut_inf, dis.eq_bot, F.cut_bot]
    · change (F.map (f d e)).range ⊔ (F.map (g d e)).range = ⊤
      rw [← F.cut_range, ← F.cut_range, ← F.cut_sup, sup, F.cut_top]

end Valid

theorem valid_still [F.LExact] [F.RExact] (h : F.Linear K L) :
    (still F).Valid E K L where
  maps hv := hv.push h
  natural_shift _ _ _ _ hf := hf.push F

theorem passenger_still [C.Tensor] [D.Tensor] {H : AddFun C D} (pair : F.Pairing F H) :
    (still F).Passenger E K pair := by
  apply Passenger.of_voice
  intro p X v _ Y d _ d' _ s _
  have sq := pair.nat (v.op d d' s) Y.id
  rw [H.map_id] at sq
  exact sq.w

end Motion
end OAI.NumberTheory.BSD.Spin
