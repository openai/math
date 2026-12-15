module

public import OAI.NumberTheory.Beal.Klein.Definitions

/-!
# Frame table

Write d for the invariants at a vector; write 0,1,2,3 for the frame columns
v,k,w,l there. We give A entries on the frame, *halved* in the four diagonal cases.
Then we use two kinds of basis:

* main: v,k,rw+sl;
* side: v,w,l.

-/

@[expose] public section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Klein.InvData

variable {R : Type} [Zero R] [NatCast R] [Add R] [Neg R] [Sub R] [Mul R] [Pow R ℕ]

def f0000 (d : InvData R) : R :=
  d.q

def f0001 (d : InvData R) : R :=
  -d.h^2

def f0003 (d : InvData R) : R :=
  -126*d.h*d.q^2 - d.t

def f0011 (d : InvData R) : R :=
  -d.h*d.t

def f0013 (d : InvData R) : R :=
  37*d.h^3*d.q - 108*d.h*d.q^4

def f0022 (d : InvData R) : R :=
  d.h^3 + 2*d.q*d.t

def f0023 (d : InvData R) : R :=
  d.j

def f0033 (d : InvData R) : R :=
  d.h^4 + 7524*d.h^2*d.q^3 + 93*d.h*d.q*d.t - 1944*d.q^6

def f0111 (d : InvData R) : R :=
  43*d.h^4*d.q + 216*d.h^2*d.q^4 - 18*d.h*d.q^2*d.t - 3*d.t^2

def f0112 (d : InvData R) : R :=
  -2*d.h*d.j

def f0113 (d : InvData R) : R :=
  -2*d.h^5 + 360*d.h^3*d.q^3 + 42*d.h^2*d.q*d.t + 1944*d.h*d.q^6 - 324*d.q^4*d.t

def f0122 (d : InvData R) : R :=
  86*d.h^3*d.q^2 + 2*d.h^2*d.t + 432*d.h*d.q^5 - 36*d.q^3*d.t

def f0123 (d : InvData R) : R :=
  -18*d.j*d.q^2

def f0133 (d : InvData R) : R :=
  -1491*d.h^4*d.q^2 - 2*d.h^3*d.t + 9396*d.h^2*d.q^5 + 486*d.h*d.q^3*d.t + 9*d.q*d.t^2

def f0222 (d : InvData R) : R :=
  -4*d.j*d.q

def f0223 (d : InvData R) : R :=
  -41*d.h^4*d.q + 828*d.h^2*d.q^4 - 12*d.h*d.q^2*d.t + 3888*d.q^7 + d.t^2

def f0233 (d : InvData R) : R :=
  -78*d.h*d.j*d.q

def f0333 (d : InvData R) : R :=
  -115*d.h^5*d.q - 428976*d.h^3*d.q^4 - 6570*d.h^2*d.q^2*d.t + 326592*d.h*d.q^7 - 3*d.h*d.t^2
    + 1944*d.q^5*d.t

def f1111 (d : InvData R) : R :=
  -16*d.h^6 + 99*d.h^4*d.q^3 - 27*d.h^3*d.q*d.t + 972*d.h^2*d.q^6 - 324*d.h*d.q^4*d.t +
    27*d.q^2*d.t^2

def f1112 (d : InvData R) : R :=
  -18*d.h*d.j*d.q^2 + 3*d.j*d.t

def f1113 (d : InvData R) : R :=
  -3273*d.h^5*d.q^2 - 29*d.h^4*d.t - 16848*d.h^3*d.q^5 + 1620*d.h^2*d.q^3*d.t +
    135*d.h*d.q*d.t^2

def f1122 (d : InvData R) : R :=
  73*d.h^5*d.q + 1152*d.h^3*d.q^4 - 96*d.h^2*d.q^2*d.t + 3888*d.h*d.q^7 - 5*d.h*d.t^2 -
    648*d.q^5*d.t

def f1123 (d : InvData R) : R :=
  147*d.h^2*d.j*d.q

def f1133 (d : InvData R) : R :=
  221*d.h^6*d.q - 45846*d.h^4*d.q^4 - 3438*d.h^3*d.q^2*d.t - 250776*d.h^2*d.q^7 -
    27*d.h^2*d.t^2 + 34020*d.h*d.q^5*d.t + 162*d.q^3*d.t^2

def f1222 (d : InvData R) : R :=
  -7*d.h^2*d.j - 36*d.j*d.q^3

def f1223 (d : InvData R) : R :=
  -7*d.h^6 - 5988*d.h^4*d.q^3 - 134*d.h^3*d.q*d.t - 29808*d.h^2*d.q^6 + 2376*d.h*d.q^4*d.t +
    36*d.q^2*d.t^2

def f1233 (d : InvData R) : R :=
  -7*d.h^3*d.j + 2322*d.h*d.j*d.q^3 + 27*d.j*d.q*d.t

def f1333 (d : InvData R) : R :=
  -7*d.h^7 + 62415*d.h^5*d.q^3 + 189*d.h^4*d.q*d.t - 731916*d.h^3*d.q^6 -
    101412*d.h^2*d.q^4*d.t - 524880*d.h*d.q^9 - 2781*d.h*d.q^2*d.t^2 - 34992*d.q^7*d.t -
    18*d.t^3

def f2222 (d : InvData R) : R :=
  237*d.h^4*d.q^2 + 3*d.h^3*d.t + 1908*d.h^2*d.q^5 + 24*d.h*d.q^3*d.t + 3888*d.q^8 -
    3*d.q*d.t^2

def f2223 (d : InvData R) : R :=
  258*d.h*d.j*d.q^2 - d.j*d.t

def f2233 (d : InvData R) : R :=
  1411*d.h^5*d.q^2 - 8*d.h^4*d.t - 105948*d.h^3*d.q^5 - 5688*d.h^2*d.q^3*d.t -
    501552*d.h*d.q^8 - 135*d.h*d.q*d.t^2 + 3888*d.q^6*d.t

def f2333 (d : InvData R) : R :=
  3933*d.h^2*d.j*d.q^2 - 15*d.h*d.j*d.t + 4860*d.j*d.q^5

def f3333 (d : InvData R) : R :=
  3912*d.h^6*d.q^2 - 11*d.h^5*d.t + 11398887*d.h^4*d.q^5 + 191349*d.h^3*d.q^3*d.t -
    20951460*d.h^2*d.q^8 + 72*d.h^2*d.q*d.t^2 - 367416*d.h*d.q^6*d.t - 6613488*d.q^11 -
    2673*d.q^4*d.t^2

def mainForm (d : InvData R) (r s : R) : Form R :=
  ⟨d.f0000,
   d.f0001,
   s*d.f0003,
   d.f0011,
   s*d.f0013,
   r^2*d.f0022+2*r*s*d.f0023+s^2*d.f0033,
   d.f0111,
   r*d.f0112+s*d.f0113,
   r^2*d.f0122+2*r*s*d.f0123+s^2*d.f0133,
   r^3*d.f0222+3*r^2*s*d.f0223+3*r*s^2*d.f0233+s^3*d.f0333,
   d.f1111,
   r*d.f1112+s*d.f1113,
   r^2*d.f1122+2*r*s*d.f1123+s^2*d.f1133,
   r^3*d.f1222+3*r^2*s*d.f1223+3*r*s^2*d.f1233+s^3*d.f1333,
   r^4*d.f2222+2*r^3*s*d.f2223+3*r^2*s^2*d.f2233+2*r*s^3*d.f2333+s^4*d.f3333⟩

def sideForm (d : InvData R) : Form R :=
  ⟨d.f0000,
   0,
   d.f0003,
   d.f0022,
   d.f0023,
   d.f0033,
   d.f0222,
   d.f0223,
   d.f0233,
   d.f0333,
   d.f2222,
   d.f2223,
   d.f2233,
   d.f2333,
   d.f3333⟩

end OAI.NumberTheory.Beal.Klein.InvData
