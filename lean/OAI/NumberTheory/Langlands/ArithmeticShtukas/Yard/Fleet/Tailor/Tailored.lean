module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard.Fleet.Outfit
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard.Fleet.Square

/-!
# Tailored square clearance
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard

open scoped Ac
open LatticeModifications Coat Cloud

variable [Wires.ExtensionKit.{0,0}]


namespace Fleet

variable (q : Fleet) (w : Height)

namespace Tailor

open Supply Filter

variable {q} {x : q.Outfit} {T : Tokens} (t : Tailor x T)
variable {a b : q.PP}

include t

lemma echoM (ha : a.Housed T) (hb : b.Housed T)
    {f : q.DMat a b} {i : q.AMat a b} {f' : x.fleet.DMat a b} {i' : x.fleet.AMat a b}
    (p : q.EchoM w f i) (e : f.Twin f') (s : ∀ᶠ j in q.U.f, (i j).Twin (i' j)) :
    x.fleet.EchoM w f' i' :=
  fun j k => t.echo w ((hb k).sub (ha j)) (p j k) (e j k) (s.mono fun _ h => h j k)

lemma liftDM (ha : a.Housed T) (hb : b.Housed T)
    {f : q.DMat a b} {f' : x.fleet.DMat a b}
    {c : q.EMat w a b} {c' : x.fleet.EMat w a b}
    (p : q.LiftDM w f c) (e : f.Twin f') (s : c.Twin c') :
    x.fleet.LiftDM w f' c' :=
  fun j k => t.liftD w ((hb k).sub (ha j)) (p j k) (e j k) (s j k)

lemma liftAM (ha : a.Housed T) (hb : b.Housed T)
    {f : q.AMat a b} {f' : x.fleet.AMat a b}
    {c : q.EMat w a b} {c' : x.fleet.EMat w a b}
    (p : q.LiftAM w f c) (e : ∀ᶠ j in q.U.f, (f j).Twin (f' j)) (s : c.Twin c') :
    x.fleet.LiftAM w f' c' :=
  fun j k => t.liftA w ((hb k).sub (ha j)) (p j k) (e.mono fun _ h => h j k) (s j k)

lemma nearM (ha : a.Housed T) (hb : b.Housed T)
    {c d : q.EMat w a b} {c' d' : x.fleet.EMat w a b}
    (p : q.NearM w c d) (e : c.Twin c') (s : d.Twin d') :
    x.fleet.NearM w c' d' :=
  fun j k => t.near w ((hb k).sub (ha j)) (p j k) (e j k) (s j k)

lemma square {c d : q.PP}
    (ha : a.Housed T) (hb : b.Housed T) (hc : c.Housed T) (hd : d.Housed T)
    {f : q.DMat a b} {f' : x.fleet.DMat a b}
    {g : q.AMat b d} {g' : x.fleet.AMat b d}
    {h : q.AMat a c} {h' : x.fleet.AMat a c}
    {k : q.DMat c d} {k' : x.fleet.DMat c d}
    (p : q.Square w f g h k)
    (ef : f.Twin f') (eg : ∀ᶠ i in q.U.f, (g i).Twin (g' i))
    (eh : ∀ᶠ i in q.U.f, (h i).Twin (h' i)) (ek : k.Twin k') :
    x.fleet.Square w f' g' h' k' := by
  obtain ⟨u,v,r,s,U,V,R,S,p⟩ := p
  have uf := u.twin_clone t.covers ha hb
  have vg := v.twin_clone t.covers hb hd
  have rh := r.twin_clone t.covers ha hc
  have sk := s.twin_clone t.covers hc hd
  exact ⟨_,_,_,_,t.liftDM w ha hb U ef uf,t.liftAM w hb hd V eg vg,
    t.liftAM w ha hc R eh rh,t.liftDM w hc hd S ek sk,
    t.nearM w ha hd p (uf.seq vg t.covers ha hb hd) (rh.seq sk t.covers ha hc hd)⟩

end Tailor

end Fleet
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard
